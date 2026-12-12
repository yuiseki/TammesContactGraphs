#!/usr/bin/env python3
"""P1 Full Independent Certificate Verification & Integrity Manifest Generator for M7c.

Regenerates all holdout certificates from fixed M7c corpora with frozen M7c_full settings,
independently verifies 100% of emitted certificates (no sampling / no --max-certs cap) using
128-bit MPFR + exact GMP mpq_t (`build/verify_m2_strict_mpfr`), checks 1-to-1 graph identity
integrity against input planar_code streams, re-verifies the 2 closed Danzer boundary
certificates, and writes `results/m7c_certificate_verification_manifest.json`.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
CORPUS_DIR = BUILD_DIR / "m7c_residual_corpus_v3"
CERT_OUT_DIR = BUILD_DIR / "m7c_repaired_certs"
RESULTS_DIR = REPO_ROOT / "results"

M7C_BIN = BUILD_DIR / "m7c_contraction_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"
DANZER_PC = BUILD_DIR / "danzer_36_convex.pc"

HOLDOUT_SPECS = [
    {
        "name": "n16_unseen_holdout_m7c",
        "role": "fresh_unseen_holdout",
        "n": 16,
        "pc_path": CORPUS_DIR / "n16_unseen_holdout_m7c_m7b_residuals.pc",
        "shards": "50,150,250,350,450,550,650,750,850,950/1000",
    },
    {
        "name": "n17_unseen_holdout_m7c",
        "role": "fresh_unseen_holdout",
        "n": 17,
        "pc_path": CORPUS_DIR / "n17_unseen_holdout_m7c_m7b_residuals.pc",
        "shards": "375,1375,2375,3375,4375,5375,6375,7375,8375,9375/10000",
    },
    {
        "name": "n17_unseen_holdout_m7b",
        "role": "retrospective_m7b_benchmark",
        "n": 17,
        "pc_path": CORPUS_DIR / "n17_unseen_holdout_m7b_m7b_residuals.pc",
        "shards": "125,1125,2125,3125,4125,5125,6125,7125,8125,9125/10000",
    },
]

FROZEN_HOLDOUT_ARGS = [
    "--poly-flags", "511",
    "--max-bnb-nodes", "8192",
    "--max-depth", "26",
    "--max-graph-ms", "100",
]

DANZER_BOUNDARY_ARGS = [
    "--poly-flags", "511",
    "--danzer-ball",
    "--max-bnb-nodes", "32768",
    "--max-depth", "44",
    "--max-graph-ms", "10000",
]


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_planar_code_records(pc_path: Path) -> list[bytes]:
    """Parse a planar_code file (with or without >>planar_code<< header) into raw graph records."""
    data = pc_path.read_bytes()
    pos = 0
    header = b">>planar_code<<"
    if data.startswith(header):
        pos = len(header)
    records: list[bytes] = []
    n_bytes = len(data)
    while pos < n_bytes:
        start = pos
        n = data[pos]
        pos += 1
        for _ in range(n):
            while pos < n_bytes and data[pos] != 0:
                pos += 1
            if pos >= n_bytes:
                raise ValueError(f"Truncated planar_code record in {pc_path} at byte {pos}")
            pos += 1  # consume terminating 0
        records.append(data[start:pos])
    return records


def audit_cert_jsonl(cert_path: Path, input_hex_set: set[str]) -> dict:
    """Independently inspect emitted certificate JSONL for completeness, uniqueness, and graph ID match."""
    line_count = 0
    seen_hexes: list[str] = []
    stage_counts: Counter[str] = Counter()
    node_type_counts: Counter[str] = Counter()
    certs_with_node: Counter[str] = Counter()
    mismatched_hexes: list[str] = []
    parse_errors = 0

    def walk_tree(node: dict, seen_in_cert: set[str]) -> None:
        t = node.get("t")
        if isinstance(t, str):
            node_type_counts[t] += 1
            seen_in_cert.add(t)
        for k in ("l", "r", "c"):
            ch = node.get(k)
            if isinstance(ch, dict):
                walk_tree(ch, seen_in_cert)

    with cert_path.open("r", encoding="utf-8") as f:
        for raw in f:
            s = raw.strip()
            if not s or not s.startswith("{"):
                continue
            line_count += 1
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                parse_errors += 1
                continue
            hx = obj.get("pc_hex", "")
            seen_hexes.append(hx)
            if hx not in input_hex_set:
                if len(mismatched_hexes) < 20:
                    mismatched_hexes.append(hx)
            stage_counts[str(obj.get("stage", "unknown"))] += 1
            tr = obj.get("tree")
            if isinstance(tr, dict):
                seen_in_cert: set[str] = set()
                walk_tree(tr, seen_in_cert)
                for nt in seen_in_cert:
                    certs_with_node[nt] += 1

    hex_counter = Counter(seen_hexes)
    duplicate_hexes = [h for h, c in hex_counter.items() if c > 1]

    return {
        "cert_line_count": line_count,
        "json_parse_errors": parse_errors,
        "unique_pc_hex_count": len(hex_counter),
        "duplicate_pc_hex_count": len(duplicate_hexes),
        "duplicate_pc_hex_samples": duplicate_hexes[:10],
        "mismatched_pc_hex_count": len(mismatched_hexes),
        "mismatched_pc_hex_samples": mismatched_hexes[:10],
        "stage_counts": dict(stage_counts),
        "tree_node_counts": dict(node_type_counts),
        "certs_containing_node_type": dict(certs_with_node),
    }


def evaluate_holdout_integrity(
    *,
    total_input: int,
    input_record_count: int,
    producer_closed: int,
    producer_unresolved: int,
    producer_error: int,
    audit: dict,
    ver_res: dict,
    verifier_returncode: int,
) -> dict:
    """Evaluate 1-to-1 certificate integrity strictly fail-closed.

    When ANY integrity invariant fails (count mismatch, duplicate pc_hex,
    input graph mismatch, JSON parse error, or verifier accounting mismatch),
    `integrity_ok` is False and `independently_verified_closed` is set to None
    (never estimated via a fallback).
    """
    total_checked = int(ver_res["total_checked"])
    passed = int(ver_res["passed"])
    failed = int(ver_res["failed"])
    not_verified = max(0, producer_closed - total_checked)

    integrity_errors: list[str] = []
    if total_input != input_record_count:
        integrity_errors.append(
            f"input_graph_count_mismatch: solver_total_input={total_input} != parsed_records={input_record_count}"
        )
    if producer_closed != audit["cert_line_count"]:
        integrity_errors.append(
            f"cert_line_count_mismatch: producer_closed={producer_closed} != cert_line_count={audit['cert_line_count']}"
        )
    if producer_closed != audit["unique_pc_hex_count"]:
        integrity_errors.append(
            f"unique_pc_hex_count_mismatch: producer_closed={producer_closed} != unique_pc_hex_count={audit['unique_pc_hex_count']}"
        )
    if audit["duplicate_pc_hex_count"] != 0:
        integrity_errors.append(
            f"duplicate_pc_hex_detected: count={audit['duplicate_pc_hex_count']}"
        )
    if audit["mismatched_pc_hex_count"] != 0:
        integrity_errors.append(
            f"input_graph_pc_hex_mismatch: count={audit['mismatched_pc_hex_count']}"
        )
    if audit["json_parse_errors"] != 0:
        integrity_errors.append(
            f"cert_json_parse_errors: count={audit['json_parse_errors']}"
        )
    if total_checked != producer_closed:
        integrity_errors.append(
            f"verifier_checked_count_mismatch: total_checked={total_checked} != producer_closed={producer_closed}"
        )
    if (passed + failed) != total_checked:
        integrity_errors.append(
            f"verifier_pass_fail_sum_mismatch: passed({passed})+failed({failed}) != total_checked({total_checked})"
        )
    expected_rc_ok = (verifier_returncode == 0) if failed == 0 else (verifier_returncode != 0)
    if not expected_rc_ok:
        integrity_errors.append(
            f"verifier_exit_code_inconsistent: rc={verifier_returncode} with failed={failed}"
        )

    integrity_ok = len(integrity_errors) == 0

    if integrity_ok:
        # Per P1-3 and P1-4: failed certs return to unresolved; only independently verified count as closed.
        verified_closed: int | None = passed
        verified_rate: float | None = passed / total_input if total_input else 0.0
        effective_unresolved: int | None = producer_unresolved + failed + not_verified
    else:
        # Fail-closed: NEVER estimate verified_closed when integrity checks fail.
        verified_closed = None
        verified_rate = None
        effective_unresolved = None

    return {
        "integrity_ok": integrity_ok,
        "integrity_errors": integrity_errors,
        "closure_status": {
            "total_input": total_input,
            "producer_closed": producer_closed,
            "independently_verified_closed": verified_closed,
            "verification_failed": failed,
            "not_verified": not_verified,
            "unresolved": effective_unresolved,
            "error": producer_error,
            "producer_closure_rate": producer_closed / total_input if total_input else 0.0,
            "independently_verified_closure_rate": verified_rate,
        },
    }


def write_manifest_fail_closed(
    manifest: dict,
    canonical_out_path: Path,
    diagnostic_out_path: Path,
) -> int:
    """Write canonical manifest on pass (rc=0) or diagnostic manifest on fail-closed (rc=1)."""
    summary = manifest["holdout_verification_summary"]
    all_integrity_ok = bool(summary.get("all_integrity_checks_passed", False))
    if all_integrity_ok:
        canonical_out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        print(
            f"\nWrote {canonical_out_path} | "
            f"verified={summary['total_independently_verified_closed']}/{summary['total_producer_closed']} "
            f"(failed={summary['total_verification_failed']}, not_verified={summary['total_not_verified']}, "
            f"integrity_ok={all_integrity_ok}) | "
            f"wall={manifest['compute_accounting']['wall_sec']}s "
            f"cpu~={manifest['compute_accounting']['total_cpu_hours_estimate']}h"
        )
        return 0

    diagnostic_out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(
        f"\nERROR: Certificate integrity check FAILED (fail-closed). "
        f"Formal projection blocked; diagnostic manifest saved to {diagnostic_out_path}",
        file=sys.stderr,
    )
    return 1


def process_holdout(spec: dict) -> dict:
    name = spec["name"]
    pc_path: Path = spec["pc_path"]
    if not pc_path.is_file():
        raise FileNotFoundError(f"Missing fixed corpus: {pc_path}")

    input_records = parse_planar_code_records(pc_path)
    input_hexes = [rec.hex() for rec in input_records]
    input_hex_set = set(input_hexes)

    cert_file = CERT_OUT_DIR / f"{name}_certs.jsonl"
    gen_cmd = [str(M7C_BIN)] + FROZEN_HOLDOUT_ARGS + ["--certs-out", str(cert_file)]
    t0 = time.time()
    p_gen = subprocess.run(gen_cmd, input=pc_path.read_bytes(), capture_output=True, check=True)
    gen_wall_sec = time.time() - t0
    gen_res = json.loads(p_gen.stdout.decode("utf-8"))

    # Audit cert file before verification
    audit = audit_cert_jsonl(cert_file, input_hex_set)
    cert_sha256 = sha256_file(cert_file)
    cert_bytes = cert_file.stat().st_size

    # Full 100% independent verification (NO --max-certs limit)
    ver_cmd = [str(VERIFIER_BIN), str(cert_file)]
    t1 = time.time()
    p_ver = subprocess.run(ver_cmd, capture_output=True)
    ver_wall_sec = time.time() - t1
    ver_res = json.loads(p_ver.stdout.decode("utf-8"))

    producer_closed = int(gen_res["certified_closed"])
    producer_unresolved = int(gen_res["unresolved"])
    producer_error = int(gen_res["error"])
    total_input = int(gen_res["total_input"])

    eval_res = evaluate_holdout_integrity(
        total_input=total_input,
        input_record_count=len(input_records),
        producer_closed=producer_closed,
        producer_unresolved=producer_unresolved,
        producer_error=producer_error,
        audit=audit,
        ver_res=ver_res,
        verifier_returncode=p_ver.returncode,
    )
    integrity_ok = eval_res["integrity_ok"]
    closure_status = eval_res["closure_status"]
    verified_closed = closure_status["independently_verified_closed"]
    failed = closure_status["verification_failed"]
    total_checked = int(ver_res["total_checked"])

    print(
        f"[P1] {name:24s}: input={total_input} | producer_closed={producer_closed} | "
        f"verified={verified_closed}/{total_checked} (failed={failed}, rc={p_ver.returncode}) | "
        f"integrity_ok={integrity_ok} | gen={gen_res['cpu_sec']:.1f}s ver={ver_res['total_verify_ms']/1000:.1f}s",
        flush=True,
    )

    return {
        "corpus_name": name,
        "evaluation_role": spec["role"],
        "n": spec["n"],
        "shards": spec["shards"],
        "input_pc_path": str(pc_path.relative_to(REPO_ROOT)),
        "input_pc_sha256": sha256_file(pc_path),
        "input_graph_count": total_input,
        "cert_file_path": str(cert_file.relative_to(REPO_ROOT)),
        "cert_file_sha256": cert_sha256,
        "cert_file_bytes": cert_bytes,
        "git_tracked_cert": False,
        "generator_command": f"./build/m7c_contraction_solver {' '.join(FROZEN_HOLDOUT_ARGS)} --certs-out {cert_file.relative_to(REPO_ROOT)} < {pc_path.relative_to(REPO_ROOT)}",
        "verifier_command": f"./build/verify_m2_strict_mpfr {cert_file.relative_to(REPO_ROOT)}",
        "verifier_version": ver_res.get("verifier_version", "unknown"),
        "verifier_exit_code": p_ver.returncode,
        "budget": {"max_graph_ms": 100, "max_bnb_nodes": 8192, "max_depth": 26, "poly_flags": 511},
        "closure_status": closure_status,
        "integrity_audit": {
            "integrity_ok": integrity_ok,
            "integrity_errors": eval_res["integrity_errors"],
            **audit,
        },
        "producer_result": {
            "certified_closed_note": "producer self-reported closure count before independent MPFR verification",
            "stages": gen_res["stages"],
            "contraction_stats": gen_res["contraction_stats"],
            "timing_ms": gen_res["timing_ms"],
            "cpu_sec": gen_res["cpu_sec"],
            "wall_sec": round(gen_wall_sec, 4),
        },
        "independent_mpfr_verification": {
            **ver_res,
            "wall_sec": round(ver_wall_sec, 4),
        },
    }


def verify_danzer_boundary_pair() -> dict:
    """Re-generate and independently verify the 2 closed Danzer boundary classes (idx=0 e=34, idx=1 e=33)."""
    records = parse_planar_code_records(DANZER_PC)
    header = b">>planar_code<<"
    results = []
    for idx, expected_e in ((0, 34), (1, 33)):
        rec = records[idx]
        pc_hex = rec.hex()
        single_pc = CERT_OUT_DIR / f"danzer_class_{idx}_e{expected_e}.pc"
        single_pc.write_bytes(header + rec)
        cert_file = CERT_OUT_DIR / f"danzer_class_{idx}_e{expected_e}_cert.jsonl"

        gen_cmd = [str(M7C_BIN)] + DANZER_BOUNDARY_ARGS + ["--certs-out", str(cert_file)]
        t0 = time.time()
        p_gen = subprocess.run(gen_cmd, input=single_pc.read_bytes(), capture_output=True, check=True)
        gen_wall = time.time() - t0
        gen_res = json.loads(p_gen.stdout.decode("utf-8"))

        ver_cmd = [str(VERIFIER_BIN), str(cert_file)]
        t1 = time.time()
        p_ver = subprocess.run(ver_cmd, capture_output=True)
        ver_wall = time.time() - t1
        ver_res = json.loads(p_ver.stdout.decode("utf-8"))

        audit = audit_cert_jsonl(cert_file, {pc_hex})
        cert_sha = sha256_file(cert_file)
        print(
            f"[P1-Danzer] idx={idx} e={expected_e}: producer_closed={gen_res['certified_closed']} "
            f"MPFR={ver_res['passed']}/{ver_res['total_checked']} (rc={p_ver.returncode}) "
            f"gen={gen_res['cpu_sec']:.2f}s ver={ver_res['total_verify_ms']/1000:.2f}s",
            flush=True,
        )
        results.append({
            "class_idx": idx,
            "edge_count": expected_e,
            "closure_meaning": "boundary_no_strict_improvement_over_uD (distinct from ordinary infeasibility)",
            "pc_hex": pc_hex,
            "input_pc_sha256": sha256_file(single_pc),
            "cert_file_path": str(cert_file.relative_to(REPO_ROOT)),
            "cert_file_sha256": cert_sha,
            "cert_file_bytes": cert_file.stat().st_size,
            "reproduction_command": (
                f"./build/m7c_contraction_solver {' '.join(DANZER_BOUNDARY_ARGS)} "
                f"--certs-out {cert_file.relative_to(REPO_ROOT)} < {single_pc.relative_to(REPO_ROOT)}"
            ),
            "verifier_command": f"./build/verify_m2_strict_mpfr {cert_file.relative_to(REPO_ROOT)}",
            "verifier_exit_code": p_ver.returncode,
            "producer_closed": int(gen_res["certified_closed"]),
            "independently_verified_boundary_closed": int(ver_res["passed"]),
            "verification_failed": int(ver_res["failed"]),
            "producer_cpu_sec": gen_res["cpu_sec"],
            "producer_wall_sec": round(gen_wall, 4),
            "verifier_ms": ver_res["total_verify_ms"],
            "verifier_wall_sec": round(ver_wall, 4),
            "integrity_audit": audit,
            "independent_mpfr_verification": ver_res,
        })

    # Also verify committed fixture tests/fixtures/danzer_34_ball_cert.jsonl
    fixture_path = REPO_ROOT / "tests" / "fixtures" / "danzer_34_ball_cert.jsonl"
    p_fix = subprocess.run([str(VERIFIER_BIN), str(fixture_path)], capture_output=True)
    fix_res = json.loads(p_fix.stdout.decode("utf-8"))
    return {
        "danzer_corpus_path": str(DANZER_PC.relative_to(REPO_ROOT)),
        "danzer_corpus_sha256": sha256_file(DANZER_PC),
        "total_convex_e2_classes": len(records),
        "closed_boundary_classes": results,
        "committed_fixture_danzer_34": {
            "path": str(fixture_path.relative_to(REPO_ROOT)),
            "sha256": sha256_file(fixture_path),
            "verifier_exit_code": p_fix.returncode,
            "passed": fix_res["passed"],
            "failed": fix_res["failed"],
            "verifier_ms": fix_res["total_verify_ms"],
        },
    }


def main() -> int:
    CERT_OUT_DIR.mkdir(parents=True, exist_ok=True)
    t_all = time.time()

    with ThreadPoolExecutor(max_workers=3) as ex:
        holdout_entries = list(ex.map(process_holdout, HOLDOUT_SPECS))

    danzer_boundary = verify_danzer_boundary_pair()

    total_producer_closed = sum(e["closure_status"]["producer_closed"] for e in holdout_entries)
    total_failed = sum(e["closure_status"]["verification_failed"] for e in holdout_entries)
    total_not_verified = sum(e["closure_status"]["not_verified"] for e in holdout_entries)
    all_integrity_ok = all(e["integrity_audit"]["integrity_ok"] for e in holdout_entries)
    total_verified_closed: int | None = (
        sum(int(e["closure_status"]["independently_verified_closed"]) for e in holdout_entries)
        if all_integrity_ok
        else None
    )

    total_gen_cpu_sec = sum(float(e["producer_result"]["cpu_sec"]) for e in holdout_entries) + sum(
        float(c["producer_cpu_sec"]) for c in danzer_boundary["closed_boundary_classes"]
    )
    total_ver_sec = sum(float(e["independent_mpfr_verification"]["total_verify_ms"]) / 1000.0 for e in holdout_entries) + sum(
        float(c["verifier_ms"]) / 1000.0 for c in danzer_boundary["closed_boundary_classes"]
    )

    manifest = {
        "schema_version": "m7c-cert-verification-manifest-v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "binaries": {
            "producer": {
                "path": str(M7C_BIN.relative_to(REPO_ROOT)),
                "sha256": sha256_file(M7C_BIN),
                "source": "scripts/m7c_contraction_solver.c",
            },
            "verifier": {
                "path": str(VERIFIER_BIN.relative_to(REPO_ROOT)),
                "sha256": sha256_file(VERIFIER_BIN),
                "source": "scripts/verify_m2_strict_mpfr.c",
                "verifier_version": holdout_entries[0]["verifier_version"],
            },
        },
        "holdout_verification_summary": {
            "sampling_removed": True,
            "max_certs_limit": None,
            "total_producer_closed": total_producer_closed,
            "total_independently_verified_closed": total_verified_closed,
            "total_verification_failed": total_failed,
            "total_not_verified": total_not_verified,
            "all_integrity_checks_passed": all_integrity_ok,
            "formal_projection_allowed": all_integrity_ok,
        },
        "holdout_corpora": {e["corpus_name"]: e for e in holdout_entries},
        "danzer_boundary_verification": danzer_boundary,
        "compute_accounting": {
            "total_generator_cpu_sec": round(total_gen_cpu_sec, 3),
            "total_verifier_sec": round(total_ver_sec, 3),
            "total_cpu_sec_estimate": round(total_gen_cpu_sec + total_ver_sec, 3),
            "total_cpu_hours_estimate": round((total_gen_cpu_sec + total_ver_sec) / 3600.0, 5),
            "wall_sec": round(time.time() - t_all, 3),
        },
    }

    return write_manifest_fail_closed(
        manifest=manifest,
        canonical_out_path=RESULTS_DIR / "m7c_certificate_verification_manifest.json",
        diagnostic_out_path=RESULTS_DIR / "m7c_certificate_verification_manifest.diagnostic.json",
    )


if __name__ == "__main__":
    raise SystemExit(main())
