#!/usr/bin/env python3
"""Track C2: Exact Sound Finite Classification of Danzer N=17 Spanning Subgraphs (M7b).

Enumerates ALL spanning subgraphs H <= G_Danzer17 (n=17, e<=34) that satisfy the
M5/M6/E2 necessary conditions:
  - minimum degree >= 3 (forced edges incident to deg-3 vertices are locked immediately!)
  - 2-connected (no cut vertex)
  - embedded planar faces all have length <= 7
  - M6 pruning conditions (tested via `build/independent_class_filter_m6_fast`)
  - M7a `m2_geometric_refuter_v2 --poly-flags 0` (convexity-only) vs `--poly-flags 255`

Uses sound degree-3 locking and branch-and-bound (NEVER brute-forcing 2^34 subsets!).
Outputs exact classification JSON to `results/m7b_danzer_subgraphs.json`.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"

PLANAR_HEADER = b">>planar_code<<"
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)
DANZER17_SUBGRAPH31_HEX = (
    "110203040500010607030001020809040001030a050001040b00020c"
    "0d070002060e080003070f09000308100a000409100b00050a110006"
    "0d0e00060c1100070c0f00080e1000090f0a000b0d00"
)


def decode_planar_code(pc_hex: str) -> Tuple[int, List[List[int]]]:
    raw = bytes.fromhex(pc_hex)
    n = raw[0]
    adj: List[List[int]] = []
    pos = 1
    for _ in range(n):
        row = []
        while raw[pos] != 0:
            row.append(raw[pos] - 1)
            pos += 1
        pos += 1
        adj.append(row)
    return n, adj


def encode_planar_code(adj: List[List[int]]) -> bytes:
    out = bytearray([len(adj)])
    for row in adj:
        for v in row:
            out.append(v + 1)
        out.append(0)
    return bytes(out)


def extract_faces(n: int, adj: List[List[int]]) -> List[List[int]]:
    pos_in = [{nb: i for i, nb in enumerate(adj[v])} for v in range(n)]
    visited = set()
    faces = []
    for u in range(n):
        for v in adj[u]:
            if (u, v) in visited:
                continue
            fc = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                fc.append(cu)
                idx = pos_in[cv][cu]
                nxt = adj[cv][(idx - 1) % len(adj[cv])]
                cu, cv = cv, nxt
            faces.append(fc)
    return faces


def is_2connected(n: int, adj: List[List[int]]) -> bool:
    for skip in range(n):
        start = 1 if skip == 0 else 0
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v != skip and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n - 1:
            return False
    return True


def are_isomorphic(n: int, adj1: List[List[int]], adj2: List[List[int]]) -> bool:
    s1 = [set(r) for r in adj1]
    s2 = [set(r) for r in adj2]
    d1 = [len(r) for r in adj1]
    d2 = [len(r) for r in adj2]
    if sorted(d1) != sorted(d2):
        return False
    inv1 = [(d1[v], tuple(sorted(d1[u] for u in s1[v]))) for v in range(n)]
    inv2 = [(d2[v], tuple(sorted(d2[u] for u in s2[v]))) for v in range(n)]
    if sorted(inv1) != sorted(inv2):
        return False
    ic = Counter(inv1)
    order = sorted(range(n), key=lambda v: (ic[inv1[v]], -d1[v]))
    cands = {v: [w for w in range(n) if inv2[w] == inv1[v]] for v in range(n)}
    mp = [-1] * n
    used = [False] * n

    def bt(i: int) -> bool:
        if i == n:
            return True
        v = order[i]
        for w in cands[v]:
            if used[w]:
                continue
            ok = True
            for u in s1[v]:
                mu = mp[u]
                if mu != -1 and mu not in s2[w]:
                    ok = False
                    break
            if not ok:
                continue
            mp[v] = w
            used[w] = True
            if bt(i + 1):
                return True
            mp[v] = -1
            used[w] = False
        return False

    return bt(0)


def main() -> int:
    t0 = time.perf_counter()
    n, adj_d = decode_planar_code(DANZER17_PC_HEX)
    _, adj_sub31 = decode_planar_code(DANZER17_SUBGRAPH31_HEX)

    edges = []
    for u in range(n):
        for v in adj_d[u]:
            if u < v:
                edges.append((u, v))
    assert len(edges) == 34

    deg0 = [len(r) for r in adj_d]
    locked_edges = [(u, v) for (u, v) in edges if deg0[u] == 3 or deg0[v] == 3]
    deletable_edges = [(u, v) for (u, v) in edges if deg0[u] > 3 and deg0[v] > 3]
    print(
        f"[Track C2] Danzer N=17: {len(edges)} edges total, "
        f"{len(locked_edges)} locked (incident to deg-3), {len(deletable_edges)} deletable.",
        flush=True,
    )

    deg = deg0[:]
    removed: Set[Tuple[int, int]] = set()
    valid_labeled: List[Tuple[List[List[int]], List[Tuple[int, int]]]] = []
    nodes_visited = 0

    def dfs(idx: int) -> None:
        nonlocal nodes_visited
        nodes_visited += 1
        if idx == len(deletable_edges):
            adj_h = [[v for v in adj_d[u] if (min(u, v), max(u, v)) not in removed] for u in range(n)]
            if not is_2connected(n, adj_h):
                return
            faces = extract_faces(n, adj_h)
            if any(len(fc) > 7 or len(fc) < 3 for fc in faces):
                return
            valid_labeled.append((adj_h, sorted(removed)))
            return
        u, v = deletable_edges[idx]
        dfs(idx + 1)
        if deg[u] > 3 and deg[v] > 3:
            deg[u] -= 1
            deg[v] -= 1
            removed.add((u, v))
            dfs(idx + 1)
            removed.remove((u, v))
            deg[u] += 1
            deg[v] += 1

    dfs(0)
    print(
        f"[Track C2] Branch-and-bound visited {nodes_visited} nodes -> "
        f"{len(valid_labeled)} labeled 2-connected delta>=3 max_f<=7 subgraphs.",
        flush=True,
    )

    iso_classes = []
    for adj_h, rem_edges in valid_labeled:
        found = False
        for cls in iso_classes:
            if are_isomorphic(n, adj_h, cls["adj"]):
                cls["labeled_count"] += 1
                found = True
                break
        if not found:
            faces = extract_faces(n, adj_h)
            f_cnt = Counter(len(fc) for fc in faces)
            pc_bytes = encode_planar_code(adj_h)
            fproc = subprocess.run(
                [str(FILTER_BIN), "--mode", "production", "--emit-survivors", "-"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            e2_pass = len(fproc.stdout) > len(PLANAR_HEADER)
            mproc0 = subprocess.run(
                [str(M2_BIN), "--poly-flags", "0", "--s4-starts", "4", "--s4-iters", "200"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            mres0 = json.loads(mproc0.stdout.decode("utf-8"))
            mproc = subprocess.run(
                [str(M2_BIN), "--poly-flags", "255", "--s4-starts", "32", "--s4-iters", "500"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            mres = json.loads(mproc.stdout.decode("utf-8"))
            is_holdout31 = are_isomorphic(n, adj_h, adj_sub31)
            iso_classes.append({
                "adj": adj_h,
                "e": 34 - len(rem_edges),
                "removed_edges_rep": [list(x) for x in rem_edges],
                "labeled_count": 1,
                "face_counts": {str(k): f_cnt[k] for k in sorted(f_cnt)},
                "max_f": max(len(fc) for fc in faces),
                "degree_sequence": sorted(len(r) for r in adj_h),
                "passes_e2_filter": e2_pass,
                "m7a_pf0_outcomes": mres0["outcomes"],
                "m7a_pf255_outcomes": mres["outcomes"],
                "pf0_refuted_nonconvex_or_stage1": mres0["outcomes"]["certified_refutation"] > 0,
                "pf255_refuted": mres["outcomes"]["certified_refutation"] > 0,
                "pf255_extra_refuted_over_pf0": (
                    mres["outcomes"]["certified_refutation"] > 0
                    and mres0["outcomes"]["certified_refutation"] == 0
                ),
                "matches_m7a_holdout_31edge": is_holdout31,
                "pc_hex": pc_bytes.hex(),
            })

    e2_survivors = [c for c in iso_classes if c["passes_e2_filter"]]
    pf0_refuted = [c for c in iso_classes if c["pf0_refuted_nonconvex_or_stage1"]]
    pf255_extra_refuted = [c for c in iso_classes if c["pf255_extra_refuted_over_pf0"]]
    e2_pf255_survivors = [c for c in e2_survivors if not c["pf255_refuted"]]

    out_classes = []
    for c in sorted(iso_classes, key=lambda x: (-x["e"], -x["labeled_count"])):
        c2 = {k: v for k, v in c.items() if k != "adj"}
        out_classes.append(c2)

    report = {
        "mission": "tammes-17-M7b",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "danzer17_edges_total": len(edges),
        "danzer17_edges_locked_deg3": len(locked_edges),
        "danzer17_edges_deletable": len(deletable_edges),
        "bnb_nodes_visited": nodes_visited,
        "valid_labeled_subgraphs_delta3_2conn_f7": len(valid_labeled),
        "distinct_isomorphism_classes": len(out_classes),
        "e2_surviving_isomorphism_classes": len(e2_survivors),
        "e2_surviving_labeled_total": sum(c["labeled_count"] for c in e2_survivors),
        "pf0_refuted_classes_nonconvex_merged_faces": len(pf0_refuted),
        "pf255_extra_refuted_over_pf0": len(pf255_extra_refuted),
        "e2_and_pf255_surviving_classes": len(e2_pf255_survivors),
        "classes": out_classes,
    }
    out_path = RESULTS_DIR / "m7b_danzer_subgraphs.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"[Track C2] Complete in {report['elapsed_sec']}s: "
        f"{len(out_classes)} iso classes ({len(e2_survivors)} pass E2, "
        f"{len(pf0_refuted)} refuted at pf=0, "
        f"{len(pf255_extra_refuted)} extra refuted at pf=255, "
        f"{len(e2_pf255_survivors)} survive both E2 & pf=255)! Wrote {out_path}",
        flush=True,
    )
    for c in out_classes:
        if c["passes_e2_filter"]:
            print(
                f"  E2-PASS e={c['e']} labeled={c['labeled_count']} faces={c['face_counts']} "
                f"holdout31={c['matches_m7a_holdout_31edge']} pf0_ref={c['pf0_refuted_nonconvex_or_stage1']} "
                f"pf255_ref={c['pf255_refuted']} pf255={c['m7a_pf255_outcomes']}",
                flush=True,
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
