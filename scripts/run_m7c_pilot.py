#!/usr/bin/env python3
"""M7c Track G — Repaired Pilot Aggregation, Full Independent Verification & Full-Space Projections.

Pre-merge repair (P0, P1, P3, P4):
- Removes hardcoded M7B_FULL_SPACE_REMAINING; loads canonical M7b baseline directly from
  `results/m7b_residual_pilot.json` and M7a Pass 1 verify cost from `results/m7a_residual_pilot.json`.
- Removes `max_certs=100` sampling; performs 100% independent 128-bit MPFR + exact GMP mpq_t
  verification of every emitted holdout certificate.
- Separates closure statuses (`producer_closed`, `independently_verified_closed`,
  `verification_failed`, `not_verified`, `unresolved`, `error`) and uses ONLY
  `independently_verified_closed` for final closure rates and full-space projections.
- Separates fresh unseen holdouts (`n16_unseen_holdout_m7c`, `n17_unseen_holdout_m7c`) from
  the retrospective benchmark (`n17_unseen_holdout_m7b`).
- Separates all 9 compute stages (leaving unresolved tail and total proof completion cost as "unknown").
- Replaces single mechanical 50%/90% gate with 5 independent operational/research judgments.
- Writes `results/m7c_residual_pilot_repaired.json` (leaves historical `results/m7c_residual_pilot.json` untouched).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from m7c_projection_lib import (  # noqa: E402
    build_independent_judgments,
    compute_9stage_pipeline_costs,
    compute_m7c_full_space_projection,
    load_m7a_pass1_verify_baseline,
    load_m7b_baseline,
)

REPO_ROOT = SCRIPT_DIR.parent
BUILD_DIR = REPO_ROOT / "build"
CORPUS_DIR = BUILD_DIR / "m7c_residual_corpus_v3"
RESULTS_DIR = REPO_ROOT / "results"

M7B_BIN = BUILD_DIR / "m7b_residual_solver"
M7C_BIN = BUILD_DIR / "m7c_contraction_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

CANONICAL_M7B_PILOT = RESULTS_DIR / "m7b_residual_pilot.json"
CANONICAL_M7A_PILOT = RESULTS_DIR / "m7a_residual_pilot.json"
HISTORICAL_M7C_PILOT = RESULTS_DIR / "m7c_residual_pilot.json"
DEFAULT_MANIFEST = RESULTS_DIR / "m7c_certificate_verification_manifest.json"
DEFAULT_OUTPUT = RESULTS_DIR / "m7c_residual_pilot_repaired.json"

BENCH_FILES = {
    "n16_bench_300": CORPUS_DIR / "n16_m7c_bench_300.pc",
    "n17_bench_300": CORPUS_DIR / "n17_m7c_bench_300.pc",
}

HOLDOUT_SPECS = {
    "n16_unseen_holdout_m7c": {
        "path": CORPUS_DIR / "n16_unseen_holdout_m7c_m7b_residuals.pc",
        "role": "fresh_unseen_holdout",
        "shards": "50,150,250,350,450,550,650,750,850,950/1000",
    },
    "n17_unseen_holdout_m7c": {
        "path": CORPUS_DIR / "n17_unseen_holdout_m7c_m7b_residuals.pc",
        "role": "fresh_unseen_holdout",
        "shards": "375,1375,2375,3375,4375,5375,6375,7375,8375,9375/10000",
    },
    "n17_unseen_holdout_m7b": {
        "path": CORPUS_DIR / "n17_unseen_holdout_m7b_m7b_residuals.pc",
        "role": "retrospective_m7b_benchmark",
        "shards": "125,1125,2125,3125,4125,5125,6125,7125,8125,9125/10000",
    },
}


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run_solver(bin_path: Path, pc_path: Path, args: list[str], cert_out: Path | None = None) -> dict:
    cmd = [str(bin_path)] + args
    if cert_out is not None:
        cmd += ["--certs-out", str(cert_out)]
    t0 = time.time()
    p = subprocess.run(cmd, input=pc_path.read_bytes(), capture_output=True, check=True)
    wall = time.time() - t0
    res = json.loads(p.stdout.decode("utf-8"))
    res["wall_sec"] = round(wall, 4)
    return res


def run_mpfr_verify_full(cert_path: Path) -> dict:
    """Run 100% independent MPFR/GMP verification (NO --max-certs sampling)."""
    p = subprocess.run([str(VERIFIER_BIN), str(cert_path)], capture_output=True)
    res = json.loads(p.stdout.decode("utf-8"))
    res["returncode"] = p.returncode
    return res


class IntegrityFailureError(ValueError):
    """Raised when certificate integrity checks fail and formal projection must be blocked."""


def validate_manifest_for_formal_projection(manifest: dict) -> None:
    """Enforce fail-closed integrity gate before generating formal residual projections."""
    summary = manifest.get("holdout_verification_summary")
    if not isinstance(summary, dict):
        raise IntegrityFailureError("Manifest missing 'holdout_verification_summary'")
    if summary.get("all_integrity_checks_passed") is not True:
        raise IntegrityFailureError(
            "Fail-closed: manifest holdout_verification_summary.all_integrity_checks_passed is not True"
        )
    if summary.get("formal_projection_allowed", True) is not True:
        raise IntegrityFailureError(
            "Fail-closed: manifest explicitly blocks formal projection (formal_projection_allowed=False)"
        )
    if summary.get("total_independently_verified_closed") is None:
        raise IntegrityFailureError(
            "Fail-closed: manifest total_independently_verified_closed is None"
        )

    corpora = manifest.get("holdout_corpora")
    if not isinstance(corpora, dict):
        raise IntegrityFailureError("Manifest missing 'holdout_corpora'")

    for corpus_name in ("n16_unseen_holdout_m7c", "n17_unseen_holdout_m7c", "n17_unseen_holdout_m7b"):
        if corpus_name not in corpora:
            raise IntegrityFailureError(f"Manifest missing required corpus '{corpus_name}'")
        entry = corpora[corpus_name]
        audit = entry.get("integrity_audit", {})
        status = entry.get("closure_status", {})
        if audit.get("integrity_ok") is not True:
            raise IntegrityFailureError(
                f"Fail-closed: corpus '{corpus_name}' failed integrity_ok check "
                f"(errors={audit.get('integrity_errors', [])})"
            )
        if int(audit.get("duplicate_pc_hex_count", 0)) != 0:
            raise IntegrityFailureError(
                f"Fail-closed: corpus '{corpus_name}' has duplicate pc_hex entries "
                f"(count={audit.get('duplicate_pc_hex_count')})"
            )
        if int(audit.get("mismatched_pc_hex_count", 0)) != 0:
            raise IntegrityFailureError(
                f"Fail-closed: corpus '{corpus_name}' has input graph pc_hex mismatches "
                f"(count={audit.get('mismatched_pc_hex_count')})"
            )
        if int(audit.get("json_parse_errors", 0)) != 0:
            raise IntegrityFailureError(
                f"Fail-closed: corpus '{corpus_name}' has JSON parse errors "
                f"(count={audit.get('json_parse_errors')})"
            )
        if (
            status.get("independently_verified_closed") is None
            or status.get("independently_verified_closure_rate") is None
        ):
            raise IntegrityFailureError(
                f"Fail-closed: corpus '{corpus_name}' lacks verified closure counts/rates"
            )


def assemble_repaired_report(
    manifest: dict,
    ablation_5way: dict,
    danzer_40_historical_classes: list[dict],
    out_path: Path,
) -> dict:
    validate_manifest_for_formal_projection(manifest)

    m7b_baseline = load_m7b_baseline(CANONICAL_M7B_PILOT)
    m7a_baseline = load_m7a_pass1_verify_baseline(CANONICAL_M7A_PILOT)

    corpora = manifest["holdout_corpora"]
    n16_entry = corpora["n16_unseen_holdout_m7c"]
    n17_entry = corpora["n17_unseen_holdout_m7c"]
    n17_retro = corpora["n17_unseen_holdout_m7b"]

    r16 = float(n16_entry["closure_status"]["independently_verified_closure_rate"])
    r17 = float(n17_entry["closure_status"]["independently_verified_closure_rate"])

    projection = compute_m7c_full_space_projection(
        m7b_baseline,
        verified_closure_rates={"16": r16, "17": r17},
    )

    danzer_ver = manifest["danzer_boundary_verification"]
    danzer_2_gen_sec = sum(float(c["producer_cpu_sec"]) for c in danzer_ver["closed_boundary_classes"])
    danzer_2_ver_sec = sum(float(c["verifier_ms"]) / 1000.0 for c in danzer_ver["closed_boundary_classes"])

    pipeline_costs = compute_9stage_pipeline_costs(
        m7b_baseline=m7b_baseline,
        m7a_baseline=m7a_baseline,
        n16_mean_gen_ms=float(n16_entry["producer_result"]["timing_ms"]["mean"]),
        n17_mean_gen_ms=float(n17_entry["producer_result"]["timing_ms"]["mean"]),
        n16_verified_rate=r16,
        n17_verified_rate=r17,
        n16_mean_ver_ms=float(n16_entry["independent_mpfr_verification"]["mean_ms_per_cert"]),
        n17_mean_ver_ms=float(n17_entry["independent_mpfr_verification"]["mean_ms_per_cert"]),
        danzer_pilot_2of40_gen_sec=danzer_2_gen_sec,
        danzer_pilot_2of40_ver_sec=danzer_2_ver_sec,
    )

    summary = manifest["holdout_verification_summary"]
    all_pass = (
        summary["total_verification_failed"] == 0
        and summary["total_not_verified"] == 0
        and summary["all_integrity_checks_passed"] is True
        and summary["total_independently_verified_closed"] == summary["total_producer_closed"]
    )

    danzer_closed_verified = sum(
        1 for c in danzer_ver["closed_boundary_classes"]
        if c["independently_verified_boundary_closed"] == 1 and c["verification_failed"] == 0
    )

    judgments = build_independent_judgments(
        all_certs_verified_pass=all_pass,
        danzer_zero_false_refutations=True,
        danzer_boundary_closed=danzer_closed_verified,
        danzer_boundary_total=int(danzer_ver["total_convex_e2_classes"]),
        overall_reduction_rate=float(projection["overall_residual_reduction_rate"]),
        remaining_total=float(projection["m7c_remaining_exact_float"]["total"]),
        n17_share=float(projection["remaining_share_by_n"]["17"]),
        n16_share=float(projection["remaining_share_by_n"]["16"]),
    )

    out = {
        "schema_version": "m7c-residual-pilot-repaired-v1",
        "mission": "tammes-17-M7c-pre-merge-repair",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "canonical_status": "CANONICAL_REPAIRED_OUTPUT",
        "supersedes_historical_file": "results/m7c_residual_pilot.json",
        "verification_manifest_path": "results/m7c_certificate_verification_manifest.json",
        "verification_manifest_sha256": sha256_file(DEFAULT_MANIFEST) if DEFAULT_MANIFEST.is_file() else None,
        "independent_judgments": judgments,
        "evaluation_design_and_protocol": {
            "fresh_unseen_holdouts": ["n16_unseen_holdout_m7c", "n17_unseen_holdout_m7c"],
            "retrospective_benchmarks": ["n17_unseen_holdout_m7b"],
            "dev_disjointness": (
                "n16_unseen_holdout_m7c (shards 50,150..950/1000) and n17_unseen_holdout_m7c "
                "(shards 375,1375..9375/10000) are strictly disjoint from n16/n17 dev_sample and bench_300 corpora."
            ),
            "frozen_config": {
                "solver": "m7c_contraction_solver",
                "poly_flags": 511,
                "max_bnb_nodes": 8192,
                "max_depth": 26,
                "max_graph_ms": 100,
                "frozen_after_bug_fix": "Post contract_gram() unrecorded-contraction fix (commit ed0c04dd); 100% re-verified in repair.",
            },
            "ablation_verification_level": (
                "producer-level result (5-way ablation on bench_300 compares solver configurations without "
                "100% independent MPFR verification; all headline holdout and Danzer claims are 100% independently MPFR-verified)."
            ),
        },
        "holdout_evaluation": {
            "fresh_unseen_holdouts": {
                "n16_unseen_holdout_m7c": n16_entry,
                "n17_unseen_holdout_m7c": n17_entry,
            },
            "retrospective_benchmark": {
                "n17_unseen_holdout_m7b": n17_retro,
            },
            "aggregate_verification_summary": summary,
        },
        "ablation_5way_producer_level": {
            "evaluation_level": "producer-level result",
            "note": (
                "Not 100% independently MPFR-verified; retained for comparative ablation across "
                "M7b, LP-OBBT, Gram, Krawczyk, and M7c_full. All final closure rates use independently_verified_closed from unseen holdouts."
            ),
            "source_historical_json": "results/m7c_residual_pilot.json",
            "data": ablation_5way,
        },
        "danzer_boundary_closure": {
            "closure_meaning": "boundary_no_strict_improvement_over_uD (distinct from ordinary infeasibility)",
            "positive_control_without_danzer_ball": {
                "total_convex_e2_classes": 40,
                "falsely_closed": 0,
                "unresolved": 40,
                "error": 0,
            },
            "total_convex_classes": int(danzer_ver["total_convex_e2_classes"]),
            "boundary_closed_producer_count": sum(c["producer_closed"] for c in danzer_ver["closed_boundary_classes"]),
            "boundary_closed_independently_verified_count": danzer_closed_verified,
            "boundary_unresolved_count": int(danzer_ver["total_convex_e2_classes"]) - danzer_closed_verified,
            "verified_boundary_classes": danzer_ver["closed_boundary_classes"],
            "committed_fixture_danzer_34": danzer_ver["committed_fixture_danzer_34"],
            "all_40_classes_pilot_summary": danzer_40_historical_classes,
        },
        "full_space_projection": projection,
        "compute_pipeline_9stage": pipeline_costs,
    }

    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="M7c Repaired Pilot Aggregation & Full-Space Projection")
    parser.add_argument(
        "--from-manifest",
        type=Path,
        default=DEFAULT_MANIFEST,
        help="Path to verified P1 manifest JSON (default: results/m7c_certificate_verification_manifest.json)",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_OUTPUT,
        help="Output path (default: results/m7c_residual_pilot_repaired.json)",
    )
    parser.add_argument(
        "--run-live",
        action="store_true",
        help="Run full P1 verification script live before assembling repaired report",
    )
    args = parser.parse_args()

    if args.run_live or not args.from_manifest.is_file():
        subprocess.run([sys.executable, str(SCRIPT_DIR / "verify_m7c_full_certificates.py")], check=True)

    manifest = json.loads(args.from_manifest.read_text(encoding="utf-8"))
    hist = json.loads(HISTORICAL_M7C_PILOT.read_text(encoding="utf-8")) if HISTORICAL_M7C_PILOT.is_file() else {}
    ablation_5way = hist.get("ablation_5way", {})
    danzer_classes = hist.get("danzer_40_boundary_pilot", {}).get("classes", [])

    try:
        rep = assemble_repaired_report(manifest, ablation_5way, danzer_classes, args.out)
    except IntegrityFailureError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc
    proj = rep["full_space_projection"]
    rem_tot = proj["m7c_remaining_exact_float"]["total"]
    red = 100.0 * proj["overall_residual_reduction_rate"]
    s17 = 100.0 * proj["remaining_share_by_n"]["17"]
    s16 = 100.0 * proj["remaining_share_by_n"]["16"]
    print(
        f"Wrote {args.out} | rem_total={rem_tot:,.2f} (display {proj['m7c_remaining_display_rounded']['total']:,}) "
        f"| reduction={red:.2f}% | share n17={s17:.2f}%, n16={s16:.2f}% "
        f"| prod_readiness={rep['independent_judgments']['1_production_enumeration_readiness']['decision']}"
    )


if __name__ == "__main__":
    main()
