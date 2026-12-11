#!/usr/bin/env python3
"""Canonical graph-by-graph survivor-set comparator for Tammes N=17 M6d.

Reads two planar_code streams/files (e.g. emitted by `independent_class_filter_m6`
and `independent_class_filter_m6_fast` or `plantri_m6`) and verifies exact
isomorphism-class set/multiset equality using Whitney-complete canonical BFS
planar codes (over all oriented and mirror starting directed edges).

Usage:
    python3 scripts/compare_m6_survivors.py ref.pc cand.pc [--json]
    python3 scripts/compare_m6_survivors.py --hash-only stream.pc [--json]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path
from typing import BinaryIO, Dict, Iterator, List, Tuple

PC_HEADER = b">>planar_code<<"


def iter_planar_code_graphs(fp: BinaryIO) -> Iterator[List[List[int]]]:
    """Yield graphs as 0-indexed cyclic neighbor lists from a planar_code stream."""
    header = fp.read(len(PC_HEADER))
    if header != PC_HEADER:
        raise ValueError(f"invalid planar_code header: {header!r}")

    data = fp.read()
    pos = 0
    total = len(data)
    while pos < total:
        n = data[pos]
        pos += 1
        if n == 0:
            raise ValueError(f"unexpected zero vertex count at offset {pos - 1}")
        adj: List[List[int]] = []
        for u in range(n):
            nbrs: List[int] = []
            while True:
                if pos >= total:
                    raise ValueError(f"truncated planar_code stream in vertex {u + 1}/{n}")
                b = data[pos]
                pos += 1
                if b == 0:
                    break
                if b > n:
                    raise ValueError(f"vertex label {b} out of range 1..{n}")
                nbrs.append(b - 1)
            adj.append(nbrs)
        yield adj


def _bfs_code(
    adj: List[List[int]],
    pos_map: List[Dict[int, int]],
    u0: int,
    v0: int,
    direction: int,
) -> Tuple[int, ...]:
    """Compute BFS planar_code starting from directed edge (u0 -> v0).

    direction = +1 traverses cyclic order forward, -1 traverses mirror order.
    """
    n = len(adj)
    label = [0] * n
    label[u0] = 1
    label[v0] = 2
    next_label = 3

    queue_u = [u0, v0]
    queue_start_nbr = [v0, u0]
    q_idx = 0
    code: List[int] = [n]

    while q_idx < len(queue_u):
        u = queue_u[q_idx]
        start_nbr = queue_start_nbr[q_idx]
        q_idx += 1

        nbrs = adj[u]
        d = len(nbrs)
        idx = pos_map[u][start_nbr]
        for step in range(d):
            w = nbrs[(idx + direction * step) % d]
            lw = label[w]
            if lw == 0:
                lw = next_label
                next_label += 1
                label[w] = lw
                queue_u.append(w)
                queue_start_nbr.append(u)
            code.append(lw)
        code.append(0)

    if len(queue_u) != n:
        raise ValueError(f"disconnected graph encountered: visited {len(queue_u)}/{n}")
    return tuple(code)


def canonical_planar_certificate(adj: List[List[int]]) -> bytes:
    """Return canonical byte certificate invariant under relabeling, rotation, and mirror.

    For 3-connected planar graphs (Whitney's theorem), the combinatorial embedding
    is unique up to orientation reversal, so minimizing the BFS planar_code over all
    2E directed edges and both orientations (+1 and -1) is a complete isomorphism
    invariant.
    """
    n = len(adj)
    pos_map: List[Dict[int, int]] = []
    min_deg = min(len(nbrs) for nbrs in adj)
    for nbrs in adj:
        pos_map.append({w: i for i, w in enumerate(nbrs)})

    # Start only from directed edges (u -> v) with minimal degree(u) and minimal degree(v)
    # among neighbors of minimal-degree vertices (an isomorphism-invariant subset).
    best_pair = None
    start_edges: List[Tuple[int, int]] = []
    for u, nbrs in enumerate(adj):
        if len(nbrs) != min_deg:
            continue
        for v in nbrs:
            pair = (min_deg, len(adj[v]))
            if best_pair is None or pair < best_pair:
                best_pair = pair
                start_edges = [(u, v)]
            elif pair == best_pair:
                start_edges.append((u, v))

    best_code: Tuple[int, ...] | None = None
    for u0, v0 in start_edges:
        for direction in (1, -1):
            c = _bfs_code(adj, pos_map, u0, v0, direction)
            if best_code is None or c < best_code:
                best_code = c

    assert best_code is not None
    return bytes(best_code)


def summarize_stream(path: Path) -> Tuple[Counter[bytes], int, str]:
    """Read a planar_code file and return (Counter[cert], total_graphs, set_sha256)."""
    counts: Counter[bytes] = Counter()
    total = 0
    with path.open("rb") as fp:
        for adj in iter_planar_code_graphs(fp):
            cert = canonical_planar_certificate(adj)
            counts[cert] += 1
            total += 1
    h = hashlib.sha256()
    for cert in sorted(counts.keys()):
        h.update(cert)
        h.update(b"\xff")
        h.update(str(counts[cert]).encode("ascii"))
        h.update(b"\xfe")
    return counts, total, h.hexdigest()


def compare_files(ref_path: Path, cand_path: Path) -> Dict[str, object]:
    """Compare two planar_code survivor files by canonical isomorphism class."""
    ref_counts, ref_total, ref_sha = summarize_stream(ref_path)
    cand_counts, cand_total, cand_sha = summarize_stream(cand_path)

    ref_dups = sum(v - 1 for v in ref_counts.values() if v > 1)
    cand_dups = sum(v - 1 for v in cand_counts.values() if v > 1)

    missing_keys = set(ref_counts.keys()) - set(cand_counts.keys())
    extra_keys = set(cand_counts.keys()) - set(ref_counts.keys())
    multiplicity_mismatches = [
        k for k in (set(ref_counts.keys()) & set(cand_counts.keys()))
        if ref_counts[k] != cand_counts[k]
    ]

    exact_match = (
        ref_total == cand_total
        and len(missing_keys) == 0
        and len(extra_keys) == 0
        and len(multiplicity_mismatches) == 0
        and ref_dups == 0
        and cand_dups == 0
    )

    return {
        "exact_match": exact_match,
        "ref_total": ref_total,
        "cand_total": cand_total,
        "ref_unique": len(ref_counts),
        "cand_unique": len(cand_counts),
        "ref_duplicates": ref_dups,
        "cand_duplicates": cand_dups,
        "missing_from_cand": len(missing_keys),
        "extra_in_cand": len(extra_keys),
        "multiplicity_mismatches": len(multiplicity_mismatches),
        "ref_canonical_sha256": ref_sha,
        "cand_canonical_sha256": cand_sha,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compare two planar_code survivor files by canonical isomorphism class."
    )
    parser.add_argument("files", nargs="+", type=Path, help="One file (--hash-only) or two files (ref cand).")
    parser.add_argument("--hash-only", action="store_true", help="Compute canonical count/hash of a single file.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    if args.hash_only:
        if len(args.files) != 1:
            parser.error("--hash-only requires exactly one file")
        counts, total, sha = summarize_stream(args.files[0])
        dups = sum(v - 1 for v in counts.values() if v > 1)
        result = {
            "total": total,
            "unique": len(counts),
            "duplicates": dups,
            "canonical_sha256": sha,
        }
        if args.json:
            print(json.dumps(result, indent=2))
        else:
            print(f"total={total} unique={len(counts)} duplicates={dups} canonical_sha256={sha}")
        return 0 if dups == 0 else 1

    if len(args.files) != 2:
        parser.error("expected exactly two files: <ref.pc> <cand.pc>")
    result = compare_files(args.files[0], args.files[1])
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(
            f"exact_match={result['exact_match']} ref={result['ref_total']} cand={result['cand_total']} "
            f"missing={result['missing_from_cand']} extra={result['extra_in_cand']} "
            f"ref_dups={result['ref_duplicates']} cand_dups={result['cand_duplicates']} "
            f"sha256={result['ref_canonical_sha256'][:16]}"
        )
    return 0 if result["exact_match"] else 1


if __name__ == "__main__":
    sys.exit(main())
