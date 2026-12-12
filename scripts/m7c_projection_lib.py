#!/usr/bin/env python3
"""Canonical M7c Full-Space Projection, Compute Pipeline, and Gate Judgment Library.

Implements P0-1, P0-2, P0-3, P1-4, P3-1, P3-2, and P3-3 without hardcoded baselines:
- Loads M7b per-n remaining residual counts directly from `results/m7b_residual_pilot.json`.
- Loads M7a Pass 1 MPFR verification cost directly from `results/m7a_residual_pilot.json`.
- Preserves full floating-point precision throughout calculations; rounds only for display.
- Uses ONLY `independently_verified_closed` rates for final residual projections.
- Explicitly separates all 9 compute stages and marks unresolved tail / total proof cost as "unknown".
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

REQUIRED_STRATA = ("13", "14", "15", "16", "17")
DEFAULT_M7B_SCENARIO = "using_n17_unseen_holdout_m7b"
DEFAULT_M7A_SCENARIO = "using_n17_unseen_holdout_m7a"


def _portable_path(path: Path) -> str:
    """Return repo-relative path when inside repository root, else basename/str without home leak."""
    repo_root = Path(__file__).resolve().parent.parent
    try:
        return str(path.resolve().relative_to(repo_root))
    except ValueError:
        return str(path)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_m7b_baseline(
    m7b_pilot_path: Path,
    scenario: str = DEFAULT_M7B_SCENARIO,
) -> dict[str, Any]:
    """Load canonical M7b per-n remaining residuals and compute baselines from JSON.

    Raises FileNotFoundError if the canonical JSON is missing, or ValueError on schema
    mismatch, missing scenario, missing strata, or non-finite / negative values.
    """
    if not m7b_pilot_path.is_file():
        raise FileNotFoundError(f"Canonical M7b pilot JSON not found: {m7b_pilot_path}")

    raw = json.loads(m7b_pilot_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(f"M7b pilot JSON root must be an object: {m7b_pilot_path}")

    projs = raw.get("full_space_projections_m7b")
    if not isinstance(projs, dict):
        raise ValueError("Missing or invalid 'full_space_projections_m7b' in M7b pilot JSON")

    sc = projs.get(scenario)
    if not isinstance(sc, dict):
        raise ValueError(f"Missing scenario '{scenario}' in 'full_space_projections_m7b'")

    by_n = sc.get("by_n")
    if not isinstance(by_n, dict):
        raise ValueError(f"Missing or invalid 'by_n' in scenario '{scenario}'")

    per_n_residual: dict[str, float] = {}
    per_n_e2_survivors: dict[str, float] = {}
    per_n_cpu: dict[str, dict[str, float]] = {}

    for k in REQUIRED_STRATA:
        if k not in by_n or not isinstance(by_n[k], dict):
            raise ValueError(f"Missing required stratum n={k} in '{scenario}.by_n'")
        entry = by_n[k]
        if "estimated_residual_m7b" not in entry:
            raise ValueError(f"Missing 'estimated_residual_m7b' for stratum n={k}")
        val = entry["estimated_residual_m7b"]
        if not isinstance(val, (int, float)) or not math.isfinite(val) or val < 0:
            raise ValueError(f"Invalid 'estimated_residual_m7b' for stratum n={k}: {val!r}")
        per_n_residual[k] = float(val)

        if "estimated_e2_survivors" in entry:
            per_n_e2_survivors[k] = float(entry["estimated_e2_survivors"])
        per_n_cpu[k] = {
            "e2_enum_cpu_hours": float(entry.get("e2_enum_cpu_hours", 0.0)),
            "m7a_pass1_cpu_hours": float(entry.get("m7a_pass1_cpu_hours", 0.0)),
            "m7b_pass2_cpu_hours": float(entry.get("m7b_pass2_cpu_hours", 0.0)),
            "m7b_pass2_mpfr_verify_cpu_hours": float(entry.get("m7b_pass2_mpfr_verify_cpu_hours", 0.0)),
        }

    total_residual = sum(per_n_residual[k] for k in REQUIRED_STRATA)
    totals = sc.get("totals", {})
    if isinstance(totals, dict) and "estimated_residual_m7b" in totals:
        json_total = float(totals["estimated_residual_m7b"])
        if abs(json_total - total_residual) > 1e-6:
            raise ValueError(
                f"M7b canonical total mismatch: sum(by_n)={total_residual} vs totals={json_total}"
            )

    return {
        "source_path": _portable_path(m7b_pilot_path),
        "source_sha256": sha256_file(m7b_pilot_path),
        "scenario": scenario,
        "by_n_estimated_residual_m7b": per_n_residual,
        "total_estimated_residual_m7b": total_residual,
        "by_n_estimated_e2_survivors": per_n_e2_survivors,
        "by_n_cpu_hours": per_n_cpu,
        "totals_from_source": totals if isinstance(totals, dict) else {},
    }


def load_m7a_pass1_verify_baseline(
    m7a_pilot_path: Path,
    scenario: str = DEFAULT_M7A_SCENARIO,
) -> dict[str, Any]:
    """Load canonical M7a Pass 1 MPFR verification CPU-hours from results/m7a_residual_pilot.json."""
    if not m7a_pilot_path.is_file():
        raise FileNotFoundError(f"Canonical M7a pilot JSON not found: {m7a_pilot_path}")
    raw = json.loads(m7a_pilot_path.read_text(encoding="utf-8"))
    projs = raw.get("full_space_projections_m7a")
    if not isinstance(projs, dict) or scenario not in projs:
        raise ValueError(f"Missing scenario '{scenario}' in 'full_space_projections_m7a'")
    sc = projs[scenario]
    totals = sc.get("totals")
    if not isinstance(totals, dict) or "strict_mpfr_verify_cpu_hours" not in totals:
        raise ValueError(f"Missing 'totals.strict_mpfr_verify_cpu_hours' in M7a scenario '{scenario}'")
    val = float(totals["strict_mpfr_verify_cpu_hours"])
    if not math.isfinite(val) or val < 0:
        raise ValueError(f"Invalid M7a Pass 1 verification CPU-hours: {val!r}")
    return {
        "source_path": _portable_path(m7a_pilot_path),
        "source_sha256": sha256_file(m7a_pilot_path),
        "scenario": scenario,
        "strict_mpfr_verify_cpu_hours": val,
        "m2_pf255_cpu_hours": float(totals.get("m2_pf255_cpu_hours", 0.0)),
        "e2_enum_cpu_hours": float(totals.get("e2_enum_cpu_hours", 0.0)),
    }


def compute_m7c_full_space_projection(
    m7b_baseline: dict[str, Any],
    verified_closure_rates: dict[str, float],
) -> dict[str, Any]:
    """Compute M7c full-space remaining residuals in full float precision from M7b baseline.

    `verified_closure_rates` maps stratum keys (e.g., {"16": rate_16, "17": rate_17}) to
    independently verified closure rates in [0.0, 1.0]. Strata not present in
    `verified_closure_rates` (e.g., n=13, 14, 15) retain their exact M7b baseline values.
    """
    base_by_n: dict[str, float] = m7b_baseline["by_n_estimated_residual_m7b"]
    base_total = sum(base_by_n[k] for k in REQUIRED_STRATA)

    for k, r in verified_closure_rates.items():
        if k not in REQUIRED_STRATA:
            raise ValueError(f"Unknown stratum key in closure rates: {k!r}")
        if not isinstance(r, (int, float)) or not math.isfinite(r) or r < 0.0 or r > 1.0:
            raise ValueError(f"Invalid closure rate for n={k}: {r!r} (must be in [0, 1])")

    remaining_by_n: dict[str, float] = {}
    closed_by_n: dict[str, float] = {}
    applied_rates: dict[str, float] = {}

    for k in REQUIRED_STRATA:
        rate = float(verified_closure_rates.get(k, 0.0))
        applied_rates[k] = rate
        base_val = float(base_by_n[k])
        rem_val = base_val * (1.0 - rate)
        if rem_val < -1e-12 or rem_val > base_val + 1e-12:
            raise ValueError(f"Invariant violation for n={k}: rem={rem_val} vs base={base_val}")
        rem_val = max(0.0, min(base_val, rem_val))
        remaining_by_n[k] = rem_val
        closed_by_n[k] = base_val - rem_val

    remaining_total = sum(remaining_by_n[k] for k in REQUIRED_STRATA)
    closed_total = base_total - remaining_total
    overall_reduction_rate = (closed_total / base_total) if base_total > 0.0 else 0.0

    remaining_share_by_n: dict[str, float] = {
        k: (remaining_by_n[k] / remaining_total if remaining_total > 0.0 else 0.0)
        for k in REQUIRED_STRATA
    }

    return {
        "m7b_baseline_provenance": {
            "source_json_path": m7b_baseline["source_path"],
            "source_json_sha256": m7b_baseline["source_sha256"],
            "scenario": m7b_baseline["scenario"],
            "json_value_path": f"full_space_projections_m7b.{m7b_baseline['scenario']}.by_n.[n].estimated_residual_m7b",
            "by_n_exact_float": {k: base_by_n[k] for k in REQUIRED_STRATA},
            "total_exact_float": base_total,
        },
        "applied_verified_closure_rates": applied_rates,
        "evaluated_strata": sorted(verified_closure_rates.keys()),
        "unevaluated_strata_kept_at_m7b": [k for k in REQUIRED_STRATA if k not in verified_closure_rates],
        "m7c_remaining_exact_float": {
            "by_n": remaining_by_n,
            "total": remaining_total,
        },
        "m7c_closed_exact_float": {
            "by_n": closed_by_n,
            "total": closed_total,
        },
        "m7c_remaining_display_rounded": {
            "by_n": {k: round(remaining_by_n[k]) for k in REQUIRED_STRATA},
            "total": round(remaining_total),
        },
        "remaining_share_by_n": remaining_share_by_n,
        "overall_residual_reduction_rate": overall_reduction_rate,
    }


def compute_9stage_pipeline_costs(
    m7b_baseline: dict[str, Any],
    m7a_baseline: dict[str, Any],
    n16_mean_gen_ms: float,
    n17_mean_gen_ms: float,
    n16_verified_rate: float,
    n17_verified_rate: float,
    n16_mean_ver_ms: float,
    n17_mean_ver_ms: float,
    danzer_pilot_2of40_gen_sec: float,
    danzer_pilot_2of40_ver_sec: float,
) -> dict[str, Any]:
    """Build the 9-stage full-space compute breakdown from canonical JSON baselines (P3-1)."""
    base_by_n = m7b_baseline["by_n_estimated_residual_m7b"]
    cpu_by_n = m7b_baseline["by_n_cpu_hours"]

    e2_cpu_h = sum(cpu_by_n[k]["e2_enum_cpu_hours"] for k in REQUIRED_STRATA)
    p1_gen_cpu_h = sum(cpu_by_n[k]["m7a_pass1_cpu_hours"] for k in REQUIRED_STRATA)
    p1_ver_cpu_h = float(m7a_baseline["strict_mpfr_verify_cpu_hours"])
    p2_gen_cpu_h = sum(cpu_by_n[k]["m7b_pass2_cpu_hours"] for k in REQUIRED_STRATA)
    p2_ver_cpu_h = sum(cpu_by_n[k]["m7b_pass2_mpfr_verify_cpu_hours"] for k in REQUIRED_STRATA)

    n16_base = base_by_n["16"]
    n17_base = base_by_n["17"]
    p3_gen_n16_h = (n16_base * n16_mean_gen_ms) / 3.6e6
    p3_gen_n17_h = (n17_base * n17_mean_gen_ms) / 3.6e6
    p3_gen_cpu_h = p3_gen_n16_h + p3_gen_n17_h

    p3_ver_n16_h = (n16_base * n16_verified_rate * n16_mean_ver_ms) / 3.6e6
    p3_ver_n17_h = (n17_base * n17_verified_rate * n17_mean_ver_ms) / 3.6e6
    p3_ver_cpu_h = p3_ver_n16_h + p3_ver_n17_h

    known_pipeline_cpu_h = (
        e2_cpu_h + p1_gen_cpu_h + p1_ver_cpu_h + p2_gen_cpu_h + p2_ver_cpu_h + p3_gen_cpu_h + p3_ver_cpu_h
    )

    return {
        "cost_scope_distinction": {
            "current_pipeline_full_space_run_cpu_hours": known_pipeline_cpu_h,
            "current_pipeline_full_space_run_note": (
                "Estimated CPU-hours to execute stages 1-7 of the CURRENT pipeline over the full "
                "E2/M7a/M7b/M7c space. This does NOT complete the Tammes N=17 proof because ~1.77M "
                "unresolved tail candidates and 38/40 Danzer boundary classes remain open."
            ),
            "total_cost_to_complete_tammes_n17_proof": "unknown",
            "total_cost_note": (
                "Cannot be bounded numerically until an effective closure method exists for the "
                "unresolved tail (~1.77M candidates) and the remaining 38/40 Danzer boundary classes."
            ),
        },
        "stages": {
            "1_e2_enumeration": {
                "cpu_hours": e2_cpu_h,
                "source_json": m7b_baseline["source_path"],
                "source_sha256": m7b_baseline["source_sha256"],
                "scenario": m7b_baseline["scenario"],
                "scope": "n=13..17 full E2 plantri + independent_class_filter_m6_fast",
            },
            "2_pass1_m7a_generation": {
                "cpu_hours": p1_gen_cpu_h,
                "source_json": m7b_baseline["source_path"],
                "source_sha256": m7b_baseline["source_sha256"],
                "scenario": m7b_baseline["scenario"],
                "scope": "n=13..17 M7a Pass 1 (pf=255) certificate generation",
            },
            "3_pass1_m7a_mpfr_verification": {
                "cpu_hours": p1_ver_cpu_h,
                "source_json": m7a_baseline["source_path"],
                "source_sha256": m7a_baseline["source_sha256"],
                "scenario": m7a_baseline["scenario"],
                "scope": "n=13..17 M7a Pass 1 128-bit MPFR verification (omitted from M7b summary; restored from M7a canonical JSON)",
            },
            "4_pass2_m7b_generation": {
                "cpu_hours": p2_gen_cpu_h,
                "source_json": m7b_baseline["source_path"],
                "source_sha256": m7b_baseline["source_sha256"],
                "scenario": m7b_baseline["scenario"],
                "scope": "n=13..17 M7b Pass 2 residual solver generation",
            },
            "5_pass2_m7b_mpfr_verification": {
                "cpu_hours": p2_ver_cpu_h,
                "source_json": m7b_baseline["source_path"],
                "source_sha256": m7b_baseline["source_sha256"],
                "scenario": m7b_baseline["scenario"],
                "scope": "n=13..17 M7b Pass 2 128-bit MPFR verification",
            },
            "6_pass3_m7c_generation": {
                "cpu_hours": p3_gen_cpu_h,
                "by_n": {"16": p3_gen_n16_h, "17": p3_gen_n17_h},
                "unit_times_ms_per_graph": {"16": n16_mean_gen_ms, "17": n17_mean_gen_ms},
                "graph_counts": {"16": n16_base, "17": n17_base},
                "scope": "n=16,17 M7c Pass 3 (M7c_full, 100ms/graph, 8192 nodes) generation; n=13..15 not run in M7c",
            },
            "7_pass3_m7c_mpfr_verification": {
                "cpu_hours": p3_ver_cpu_h,
                "by_n": {"16": p3_ver_n16_h, "17": p3_ver_n17_h},
                "unit_times_ms_per_cert": {"16": n16_mean_ver_ms, "17": n17_mean_ver_ms},
                "verified_closure_rates": {"16": n16_verified_rate, "17": n17_verified_rate},
                "scope": "n=16,17 M7c Pass 3 128-bit MPFR verification (from 100% full-corpus verification timings)",
            },
            "8_danzer_boundary_closure": {
                "cpu_hours": "unknown",
                "pilot_measured_2_of_40_classes_cpu_hours": (danzer_pilot_2of40_gen_sec + danzer_pilot_2of40_ver_sec) / 3600.0,
                "closed_classes": 2,
                "total_classes": 40,
                "scope": "2/40 classes verified; remaining 38/40 classes unresolved (cost unknown)",
            },
            "9_unresolved_tail_closure": {
                "cpu_hours": "unknown",
                "note": "Never zero: ~1.77M remaining residual candidates require new closure methods in M8+.",
            },
        },
    }


def build_independent_judgments(
    all_certs_verified_pass: bool,
    danzer_zero_false_refutations: bool,
    danzer_boundary_closed: int,
    danzer_boundary_total: int,
    overall_reduction_rate: float,
    remaining_total: float,
    n17_share: float,
    n16_share: float,
) -> dict[str, Any]:
    """Build the 5 independent operational/research judgments + PR merge separation (P3-3)."""
    return {
        "pr_merge_readiness": {
            "decision": "READY_FOR_RE_REVIEW" if (all_certs_verified_pass and danzer_zero_false_refutations) else "BLOCKED",
            "rationale": (
                "Separated from production enumeration readiness: PR #20 merges M7c contraction research, "
                "100% independently verified holdout certificates, repaired canonical projections, and real CI regression tests."
            ),
        },
        "1_production_enumeration_readiness": {
            "decision": "NO-GO",
            "rationale": (
                f"Overall residual reduction is {100.0 * overall_reduction_rate:.2f}%, leaving ~{round(remaining_total):,} "
                f"unresolved candidates ({100.0 * n17_share:.1f}% at n=17, {100.0 * n16_share:.1f}% at n=16) "
                f"and {danzer_boundary_total - danzer_boundary_closed}/{danzer_boundary_total} Danzer boundary classes open."
            ),
        },
        "2_contraction_architecture_validity": {
            "decision": "VALIDATED" if (all_certs_verified_pass and danzer_zero_false_refutations) else "NEEDS_FIX",
            "rationale": (
                "m2-v4.0 explicit contraction-tree format (B/G/K/E/D nodes) achieves 100% independent 128-bit MPFR + "
                "exact GMP mpq_t verification across all holdout certificates and 0/40 false refutations on Danzer positive controls."
            ),
        },
        "3_gram_propagation_research_continuation": {
            "decision": "CONDITIONAL GO",
            "rationale": (
                "Algebraic 3-point/4-point Gram propagation drives almost all M7c residual closure gains at low overhead, "
                "justifying a targeted next mission (Gram-only default, higher-order Gram/Schur complement, n=17 core closure)."
            ),
        },
        "4_danzer_boundary_closure_status": {
            "decision": f"PARTIAL_PILOT ({danzer_boundary_closed}/{danzer_boundary_total} classes)",
            "rationale": (
                "End-to-end global closure of 34-edge G_D and one 33-edge subgraph is independently MPFR-verified as "
                "'no strict improvement over u_D'; 38/40 classes remain open due to positive-dimensional deformation manifolds."
            ),
        },
        "5_remaining_proof_obligations": {
            "decision": "OPEN",
            "obligations": [
                f"Close remaining ~{round(remaining_total):,} unresolved residual candidates (predominantly n=17 at ~{100.0 * n17_share:.1f}%).",
                f"Close remaining {danzer_boundary_total - danzer_boundary_closed}/{danzer_boundary_total} convex E2 Danzer spanning-subgraph classes.",
                "Bridge/audit the C/MPFR verifier against Lean 4 abstract soundness theorems (Lean theorems do not yet formally verify the C implementation).",
                "Execute full-space E2 + Pass 1-3 + tail closure with 100% independent certificate verification.",
            ],
        },
    }
