#!/usr/bin/env python3
"""
M8a Track C/E — Fail-Closed 100% Independent Certificate Verifier

Verifies EVERY certificate in an M8a/M7c JSONL certificate file using the
independent 128-bit MPFR + exact GMP mpq_t verifier (`build/verify_m2_strict_mpfr`)
with ZERO sampling and strict fail-closed corpus integrity checks:
  1. No empty/corrupt JSON lines.
  2. Every certificate has a valid integer `idx` within `[0, corpus_size)`.
  3. Zero duplicate `idx` values.
  4. Every certificate's `pc_hex` matches the exact `idx`-th graph in the input `.pc` corpus.
  5. `total_checked == len(certs)`, `passed == len(certs)`, and `failed == 0`.

On ANY integrity or verification failure, returns a non-zero exit code (fail-closed)
and never fabricates a fallback closure count.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
from typing import Any, Dict, List, Optional, Tuple

PLANAR_CODE_HEADER = b">>planar_code<<"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_planar_code_graphs(pc_path: pathlib.Path) -> List[bytes]:
    """Read all graphs from a `>>planar_code<<` file as raw byte records."""
    data = pc_path.read_bytes()
    if not data.startswith(PLANAR_CODE_HEADER):
        raise ValueError(f"{pc_path}: missing >>planar_code<< header")
    pos = len(PLANAR_CODE_HEADER)
    n_bytes = len(data)
    graphs: List[bytes] = []
    while pos < n_bytes:
        start = pos
        nv = data[pos]
        pos += 1
        zeros = 0
        while zeros < nv:
            if pos >= n_bytes:
                raise ValueError(f"{pc_path}: truncated planar_code graph at byte {start}")
            if data[pos] == 0:
                zeros += 1
            pos += 1
        graphs.append(data[start:pos])
    return graphs


def write_planar_code_graphs(pc_path: pathlib.Path, graphs: List[bytes]) -> None:
    pc_path.parent.mkdir(parents=True, exist_ok=True)
    with pc_path.open("wb") as f:
        f.write(PLANAR_CODE_HEADER)
        for g in graphs:
            f.write(g)


def verify_certificate_file(
    corpus_pc: pathlib.Path,
    certs_jsonl: pathlib.Path,
    verifier_bin: pathlib.Path = pathlib.Path("build/verify_m2_strict_mpfr"),
    allow_custom_u: bool = False,
) -> Dict[str, Any]:
    """Run 100% independent MPFR+GMP verification + strict fail-closed integrity checks."""
    graphs = read_planar_code_graphs(corpus_pc)
    corpus_size = len(graphs)
    corpus_hex = [g.hex() for g in graphs]

    integrity_errors: List[str] = []
    certs: List[Dict[str, Any]] = []
    seen_idx = set()
    refutation_kind_counts: Dict[str, int] = {}
    stage_counts: Dict[str, int] = {}

    if not certs_jsonl.is_file():
        raise FileNotFoundError(f"Certificate file not found: {certs_jsonl}")

    with certs_jsonl.open("r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, start=1):
            s = raw.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except json.JSONDecodeError as e:
                integrity_errors.append(f"line {line_no}: invalid JSON ({e})")
                continue
            certs.append(obj)
            idx = obj.get("idx")
            pc_hex = obj.get("pc_hex")
            if not isinstance(idx, int) or idx < 0 or idx >= corpus_size:
                integrity_errors.append(
                    f"line {line_no}: idx={idx!r} out of range [0, {corpus_size})"
                )
            else:
                if idx in seen_idx:
                    integrity_errors.append(f"line {line_no}: duplicate idx={idx}")
                seen_idx.add(idx)
                if pc_hex != corpus_hex[idx]:
                    integrity_errors.append(
                        f"line {line_no}: pc_hex mismatch at idx={idx}"
                    )
            rk = obj.get("refutation_kind", "unspecified_legacy")
            refutation_kind_counts[rk] = refutation_kind_counts.get(rk, 0) + 1
            st = obj.get("stage", "unknown")
            stage_counts[st] = stage_counts.get(st, 0) + 1

    # Always run independent verifier on 100% of certificates (ZERO sampling)
    cmd = [str(verifier_bin), str(certs_jsonl)]
    if allow_custom_u:
        cmd.append("--allow-custom-u")
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0 and not proc.stdout.strip():
        raise RuntimeError(
            f"Verifier failed to run (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    v_out = json.loads(proc.stdout)

    total_checked = int(v_out.get("total_checked", -1))
    passed = int(v_out.get("passed", -1))
    failed = int(v_out.get("failed", -1))

    if total_checked != len(certs):
        integrity_errors.append(
            f"cert count mismatch: jsonl has {len(certs)} lines, verifier checked {total_checked}"
        )
    if failed != 0 or passed != len(certs):
        integrity_errors.append(
            f"independent verification failed: passed={passed}, failed={failed}, total={len(certs)}"
        )

    integrity_ok = len(integrity_errors) == 0

    return {
        "corpus_pc": str(corpus_pc),
        "corpus_sha256": sha256_file(corpus_pc),
        "corpus_size": corpus_size,
        "certs_jsonl": str(certs_jsonl),
        "certs_sha256": sha256_file(certs_jsonl),
        "cert_count": len(certs),
        "integrity_ok": integrity_ok,
        "integrity_errors": integrity_errors,
        "verified_closed": passed if integrity_ok else None,
        "verifier_version": v_out.get("verifier_version"),
        "verifier_total_checked": total_checked,
        "verifier_passed": passed,
        "verifier_failed": failed,
        "verifier_total_ms": v_out.get("total_verify_ms"),
        "verifier_mean_ms": v_out.get("mean_ms_per_cert"),
        "verifier_by_stage": v_out.get("by_stage", {}),
        "verifier_failures": v_out.get("failures", []),
        "refutation_kind_counts": refutation_kind_counts,
        "stage_counts": stage_counts,
        "sampling_used": False,
    }


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Fail-closed 100% independent MPFR+GMP verification of M8a certificates."
    )
    ap.add_argument("--corpus-pc", required=True, type=pathlib.Path)
    ap.add_argument("--certs-jsonl", required=True, type=pathlib.Path)
    ap.add_argument(
        "--verifier-bin",
        default=pathlib.Path("build/verify_m2_strict_mpfr"),
        type=pathlib.Path,
    )
    ap.add_argument("--manifest-out", type=pathlib.Path, default=None)
    ap.add_argument("--allow-custom-u", action="store_true")
    args = ap.parse_args(argv)

    result = verify_certificate_file(
        corpus_pc=args.corpus_pc,
        certs_jsonl=args.certs_jsonl,
        verifier_bin=args.verifier_bin,
        allow_custom_u=args.allow_custom_u,
    )

    if args.manifest_out is not None:
        args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
        args.manifest_out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(result, indent=2))
    return 0 if result["integrity_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
