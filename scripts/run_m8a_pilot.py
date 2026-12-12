#!/usr/bin/env python3
"""
M8a Track E, F, H — Residual Corpus v4 Builder, Controlled Ablation, Unseen Holdout,
100% Independent Verification, Danzer Applicability Pilot, and Full-Space Projection Impact.

Strictly reads canonical baselines from `results/m7b_residual_pilot.json` and
`results/m7c_residual_pilot_repaired.json` (zero hardcoded baseline constants) and
never emits a projection unless 100% of generated certificates pass fail-closed
128-bit MPFR + exact GMP mpq_t verification.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys
import time
from typing import Any, Dict, List, Set

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from verify_m8a_full_certificates import (
    read_planar_code_graphs,
    sha256_file,
    verify_certificate_file,
    write_planar_code_graphs,
)

M7B_CANONICAL = pathlib.Path("results/m7b_residual_pilot.json")
M7C_CANONICAL = pathlib.Path("results/m7c_residual_pilot_repaired.json")
SOLVER_BIN = pathlib.Path("build/m8a_stress_solver")
VERIFIER_BIN = pathlib.Path("build/verify_m2_strict_mpfr")


def load_closed_indices(certs_jsonl: pathlib.Path) -> Set[int]:
    closed: Set[int] = set()
    with certs_jsonl.open("r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s:
                continue
            obj = json.loads(s)
            closed.add(int(obj["idx"]))
    return closed


def extract_m7c_unresolved(
    input_pc: pathlib.Path, m7c_certs_jsonl: pathlib.Path
) -> List[bytes]:
    all_graphs = read_planar_code_graphs(input_pc)
    closed = load_closed_indices(m7c_certs_jsonl)
    return [g for i, g in enumerate(all_graphs) if i not in closed]


def edge_count_histogram(graphs: List[bytes]) -> Dict[str, int]:
    hist: Dict[str, int] = {}
    for g in graphs:
        nv = g[0]
        # Each edge appears twice in planar_code neighbor lists (excluding nv zero terminators)
        n_entries = len(g) - 1 - nv
        ne = n_entries // 2
        key = str(ne)
        hist[key] = hist.get(key, 0) + 1
    return dict(sorted(hist.items(), key=lambda kv: int(kv[0])))


def run_solver_and_verify(
    label: str,
    corpus_pc: pathlib.Path,
    certs_out: pathlib.Path,
    stress_mode: str,
    max_graph_ms: int,
    max_bnb_nodes: int,
    max_depth: int = 24,
    reuse_existing: bool = False,
) -> Dict[str, Any]:
    certs_out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(SOLVER_BIN),
        "--stress-mode",
        stress_mode,
        "--max-graph-ms",
        str(max_graph_ms),
        "--max-bnb-nodes",
        str(max_bnb_nodes),
        "--max-depth",
        str(max_depth),
        "--certs-out",
        str(certs_out),
    ]
    if reuse_existing and certs_out.is_file():
        wall_s = 0.0
        solver_json = {"reused_existing_certs": True}
    else:
        t0 = time.perf_counter()
        with corpus_pc.open("rb") as fin:
            proc = subprocess.run(cmd, stdin=fin, capture_output=True, text=True)
        wall_s = time.perf_counter() - t0
        if proc.returncode != 0:
            raise RuntimeError(
                f"[{label}] solver failed (rc={proc.returncode}): {proc.stderr.strip()}"
            )
        solver_json = json.loads(proc.stdout)

    # 100% independent MPFR + exact GMP mpq_t verification (fail-closed)
    verify_res = verify_certificate_file(
        corpus_pc=corpus_pc,
        certs_jsonl=certs_out,
        verifier_bin=VERIFIER_BIN,
    )
    if not verify_res["integrity_ok"]:
        raise RuntimeError(
            f"[{label}] FAIL-CLOSED: independent verification/integrity failed: "
            f"{verify_res['integrity_errors']}"
        )

    n_total = verify_res["corpus_size"]
    n_verified = verify_res["verified_closed"]
    return {
        "label": label,
        "corpus_pc": str(corpus_pc),
        "corpus_size": n_total,
        "stress_mode": stress_mode,
        "max_graph_ms": max_graph_ms,
        "max_bnb_nodes": max_bnb_nodes,
        "max_depth": max_depth,
        "solver_wall_sec": round(wall_s, 4),
        "solver_summary": solver_json,
        "verified_closed": n_verified,
        "verified_closure_rate": n_verified / n_total if n_total else 0.0,
        "verification": verify_res,
    }


def compute_full_space_projection(
    m7b_path: pathlib.Path,
    m7c_path: pathlib.Path,
    n17_additional_closure_rate: float,
    scenario_note: str,
) -> Dict[str, Any]:
    """Dynamically compute full-space remaining projections from canonical M7b & M7c JSONs."""
    m7b = json.loads(m7b_path.read_text(encoding="utf-8"))
    m7c = json.loads(m7c_path.read_text(encoding="utf-8"))

    # Locate exact canonical M7c by_n estimates
    m7c_proj = m7c["full_space_projection"]["m7c_remaining_exact_float"]
    by_n_m7c = m7c_proj["by_n"]

    by_n_out: Dict[str, Any] = {}
    total_m7c_exact = 0.0
    total_m8a_exact = 0.0

    for n_str in ["13", "14", "15", "16", "17"]:
        base_m7c = float(by_n_m7c[n_str])
        total_m7c_exact += base_m7c
        if n_str == "17":
            rem_m8a = base_m7c * (1.0 - n17_additional_closure_rate)
            applied_rate = n17_additional_closure_rate
        else:
            rem_m8a = base_m7c
            applied_rate = 0.0
        total_m8a_exact += rem_m8a
        by_n_out[n_str] = {
            "baseline_m7c_exact": base_m7c,
            "baseline_m7c_rounded": round(base_m7c),
            "m8a_additional_closure_rate": applied_rate,
            "estimated_residual_m8a_exact": rem_m8a,
            "estimated_residual_m8a_rounded": round(rem_m8a),
        }

    # Verify sum invariant
    sum_check = sum(by_n_out[k]["estimated_residual_m8a_exact"] for k in by_n_out)
    assert abs(sum_check - total_m8a_exact) < 1e-9

    # Also record canonical M7b baseline for provenance
    m7b_total = float(
        m7b["full_space_projections_m7b"]["using_n17_unseen_holdout_m7b"]["total_estimated_residual_m7b"]
    )

    return {
        "scenario_note": scenario_note,
        "provenance": {
            "m7b_canonical_path": str(m7b_path),
            "m7b_canonical_sha256": sha256_file(m7b_path),
            "m7c_canonical_path": str(m7c_path),
            "m7c_canonical_sha256": sha256_file(m7c_path),
        },
        "by_n": by_n_out,
        "total_m7b_exact": m7b_total,
        "total_m7c_exact": total_m7c_exact,
        "total_m7c_rounded": round(total_m7c_exact),
        "total_m8a_exact": total_m8a_exact,
        "total_m8a_rounded": round(total_m8a_exact),
        "additional_reduction_vs_m7c_total": (
            (total_m7c_exact - total_m8a_exact) / total_m7c_exact if total_m7c_exact else 0.0
        ),
        "n17_share_of_m8a_residual": (
            by_n_out["17"]["estimated_residual_m8a_exact"] / total_m8a_exact
            if total_m8a_exact
            else 0.0
        ),
        "n16_share_of_m8a_residual": (
            by_n_out["16"]["estimated_residual_m8a_exact"] / total_m8a_exact
            if total_m8a_exact
            else 0.0
        ),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run M8a Track E/F/H pilot experiments.")
    ap.add_argument("--dev-n", type=int, default=300)
    ap.add_argument("--holdout-n", type=int, default=500)
    ap.add_argument("--reuse-existing-certs", action="store_true")
    args = ap.parse_args()

    out_dir = pathlib.Path("build/m8a_corpus_v4")
    certs_dir = pathlib.Path("build/m8a_certs")
    out_dir.mkdir(parents=True, exist_ok=True)
    certs_dir.mkdir(parents=True, exist_ok=True)

    # 1. Build Residual Corpus v4 (M7c-unresolved n=17 graphs)
    src_m7c_pc = pathlib.Path(
        "build/m7c_residual_corpus_v3/n17_unseen_holdout_m7c_m7b_residuals.pc"
    )
    src_m7c_certs = pathlib.Path(
        "build/m7c_repaired_certs/n17_unseen_holdout_m7c_certs.jsonl"
    )
    src_m7b_pc = pathlib.Path(
        "build/m7c_residual_corpus_v3/n17_unseen_holdout_m7b_m7b_residuals.pc"
    )
    src_m7b_certs = pathlib.Path(
        "build/m7c_repaired_certs/n17_unseen_holdout_m7b_certs.jsonl"
    )

    unres_m7c = extract_m7c_unresolved(src_m7c_pc, src_m7c_certs)
    unres_m7b = extract_m7c_unresolved(src_m7b_pc, src_m7b_certs)

    assert len(unres_m7c) >= args.dev_n + args.holdout_n, (
        f"Need {args.dev_n + args.holdout_n} unresolved m7c graphs, got {len(unres_m7c)}"
    )
    assert len(unres_m7b) >= args.holdout_n, (
        f"Need {args.holdout_n} unresolved m7b graphs, got {len(unres_m7b)}"
    )

    dev_graphs = unres_m7c[: args.dev_n]
    holdout_m7c_graphs = unres_m7c[args.dev_n : args.dev_n + args.holdout_n]
    holdout_m7b_graphs = unres_m7b[: args.holdout_n]

    dev_pc = out_dir / f"n17_m7c_unresolved_dev_{args.dev_n}.pc"
    holdout_m7c_pc = out_dir / f"n17_m7c_unresolved_holdout_m7c_{args.holdout_n}.pc"
    holdout_m7b_pc = out_dir / f"n17_m7c_unresolved_holdout_m7b_{args.holdout_n}.pc"

    write_planar_code_graphs(dev_pc, dev_graphs)
    write_planar_code_graphs(holdout_m7c_pc, holdout_m7c_graphs)
    write_planar_code_graphs(holdout_m7b_pc, holdout_m7b_graphs)

    corpus_manifest = {
        "corpus_version": "m8a_residual_corpus_v4",
        "target_stratum": "n=17, rattler-free, M7c-verified-unresolved general residuals",
        "sources": {
            "n17_unseen_holdout_m7c": {
                "source_pc": str(src_m7c_pc),
                "source_certs": str(src_m7c_certs),
                "total_m7c_unresolved": len(unres_m7c),
                "edge_count_histogram": edge_count_histogram(unres_m7c),
            },
            "n17_unseen_holdout_m7b": {
                "source_pc": str(src_m7b_pc),
                "source_certs": str(src_m7b_certs),
                "total_m7c_unresolved": len(unres_m7b),
                "edge_count_histogram": edge_count_histogram(unres_m7b),
            },
        },
        "splits": {
            "dev_ablation": {
                "path": str(dev_pc),
                "sha256": sha256_file(dev_pc),
                "count": len(dev_graphs),
                "source": "n17_unseen_holdout_m7c[0:dev_n]",
                "edge_count_histogram": edge_count_histogram(dev_graphs),
            },
            "unseen_holdout_m7c": {
                "path": str(holdout_m7c_pc),
                "sha256": sha256_file(holdout_m7c_pc),
                "count": len(holdout_m7c_graphs),
                "source": "n17_unseen_holdout_m7c[dev_n:dev_n+holdout_n] (strictly disjoint from dev)",
                "edge_count_histogram": edge_count_histogram(holdout_m7c_graphs),
            },
            "unseen_holdout_m7b": {
                "path": str(holdout_m7b_pc),
                "sha256": sha256_file(holdout_m7b_pc),
                "count": len(holdout_m7b_graphs),
                "source": "n17_unseen_holdout_m7b[0:holdout_n] (independent holdout family)",
                "edge_count_histogram": edge_count_histogram(holdout_m7b_graphs),
            },
        },
    }
    pathlib.Path("results/m8a_residual_corpus_manifest.json").write_text(
        json.dumps(corpus_manifest, indent=2) + "\n", encoding="utf-8"
    )
    print(f"[Corpus v4] Built dev={len(dev_graphs)}, holdout_m7c={len(holdout_m7c_graphs)}, holdout_m7b={len(holdout_m7b_graphs)}", file=sys.stderr)

    # 2. Controlled 5-way Ablation on dev_300
    ablation_configs = [
        ("A0_m7c_baseline_250ms", "none", 250, 8192),
        ("A1_m8a_root_only_250ms", "root", 250, 8192),
        ("A2_m8a_dynamic_250ms", "dynamic", 250, 8192),
        ("A3_m7c_baseline_100ms", "none", 100, 4096),
        ("A4_m8a_dynamic_100ms", "dynamic", 100, 4096),
    ]
    ablation_results: Dict[str, Any] = {}
    for label, mode, ms, nodes in ablation_configs:
        print(f"[Ablation] Running {label}...", file=sys.stderr)
        ablation_results[label] = run_solver_and_verify(
            label=label,
            corpus_pc=dev_pc,
            certs_out=certs_dir / f"{label}.jsonl",
            stress_mode=mode,
            max_graph_ms=ms,
            max_bnb_nodes=nodes,
            reuse_existing=args.reuse_existing_certs,
        )

    # 3. Unseen Holdout Evaluation (250ms, 8192 nodes: none vs dynamic on BOTH unseen holdouts)
    holdout_results: Dict[str, Any] = {}
    for split_name, pc_path in [
        ("holdout_m7c_500", holdout_m7c_pc),
        ("holdout_m7b_500", holdout_m7b_pc),
    ]:
        for mode in ["none", "dynamic"]:
            label = f"{split_name}_{mode}_250ms"
            print(f"[Holdout] Running {label}...", file=sys.stderr)
            holdout_results[label] = run_solver_and_verify(
                label=label,
                corpus_pc=pc_path,
                certs_out=certs_dir / f"{label}.jsonl",
                stress_mode=mode,
                max_graph_ms=250,
                max_bnb_nodes=8192,
                reuse_existing=args.reuse_existing_certs,
            )

    # 4. Track F — Danzer Boundary Applicability Pilot
    danzer_pilot: Dict[str, Any] = {}
    for dlabel, dpc in [
        ("danzer17_e34", pathlib.Path("build/danzer17.pc")),
        ("danzer_40_convex", pathlib.Path("build/danzer_40_convex.pc")),
        ("danzer_class_1_e33", pathlib.Path("build/m7c_repaired_certs/danzer_class_1_e33.pc")),
    ]:
        if dpc.is_file():
            print(f"[Track F Danzer] Running {dlabel}...", file=sys.stderr)
            danzer_pilot[dlabel] = run_solver_and_verify(
                label=f"track_f_{dlabel}",
                corpus_pc=dpc,
                certs_out=certs_dir / f"track_f_{dlabel}.jsonl",
                stress_mode="dynamic",
                max_graph_ms=250,
                max_bnb_nodes=8192,
                reuse_existing=args.reuse_existing_certs,
            )

    # 5. Full-space projection impact (both gross dynamic rate & net incremental rate over none@250ms)
    h_m7c_dyn = holdout_results["holdout_m7c_500_dynamic_250ms"]
    h_m7c_none = holdout_results["holdout_m7c_500_none_250ms"]
    h_m7b_dyn = holdout_results["holdout_m7b_500_dynamic_250ms"]
    h_m7b_none = holdout_results["holdout_m7b_500_none_250ms"]

    combined_n = h_m7c_dyn["corpus_size"] + h_m7b_dyn["corpus_size"]
    combined_dyn_closed = h_m7c_dyn["verified_closed"] + h_m7b_dyn["verified_closed"]
    combined_none_closed = h_m7c_none["verified_closed"] + h_m7b_none["verified_closed"]
    combined_dyn_rate = combined_dyn_closed / combined_n
    combined_net_stress_rate = (combined_dyn_closed - combined_none_closed) / combined_n

    projections = {
        "using_holdout_m7c_500_dynamic_gross": compute_full_space_projection(
            M7B_CANONICAL,
            M7C_CANONICAL,
            h_m7c_dyn["verified_closure_rate"],
            "Gross verified closure rate of M8a dynamic @250ms on unseen holdout_m7c_500 (includes both optimality_infeasible and geometrically_infeasible closures on M7c-unresolved graphs).",
        ),
        "using_combined_1000_dynamic_gross": compute_full_space_projection(
            M7B_CANONICAL,
            M7C_CANONICAL,
            combined_dyn_rate,
            "Gross verified closure rate of M8a dynamic @250ms across combined 1,000 unseen M7c-unresolved n=17 graphs (500 m7c + 500 m7b).",
        ),
        "using_combined_1000_net_stress_increment": compute_full_space_projection(
            M7B_CANONICAL,
            M7C_CANONICAL,
            max(0.0, combined_net_stress_rate),
            "Net incremental verified closure rate attributable strictly to M8a stress refutation over matched-budget M7c baseline (none @250ms) across 1,000 unseen n=17 graphs.",
        ),
    }

    # 6. Aggregate Track H verifier latency summary across all verified certificates
    all_runs = list(ablation_results.values()) + list(holdout_results.values())
    total_verified_certs = sum(r["verified_closed"] for r in all_runs)
    stage_latency: Dict[str, Dict[str, Any]] = {}
    for r in all_runs:
        for st, info in r["verification"]["verifier_by_stage"].items():
            cur = stage_latency.setdefault(st, {"total": 0, "passed": 0, "failed": 0, "time_ms": 0.0})
            cur["total"] += int(info["total"])
            cur["passed"] += int(info["passed"])
            cur["failed"] += int(info["failed"])
            cur["time_ms"] += float(info["time_ms"])
    for st, cur in stage_latency.items():
        cur["mean_ms"] = round(cur["time_ms"] / cur["total"], 4) if cur["total"] else 0.0
        cur["time_ms"] = round(cur["time_ms"], 3)

    pilot_out = {
        "mission": "tammes-17-M8a",
        "solver": str(SOLVER_BIN),
        "verifier": str(VERIFIER_BIN),
        "ablation_dev_300": ablation_results,
        "unseen_holdouts": holdout_results,
        "combined_unseen_1000_summary": {
            "total_graphs": combined_n,
            "none_250ms_verified_closed": combined_none_closed,
            "none_250ms_rate": combined_none_closed / combined_n,
            "dynamic_250ms_verified_closed": combined_dyn_closed,
            "dynamic_250ms_rate": combined_dyn_rate,
            "net_additional_closures_from_stress": combined_dyn_closed - combined_none_closed,
            "net_additional_rate_from_stress": combined_net_stress_rate,
            "relative_closure_gain_vs_matched_baseline": (
                (combined_dyn_closed - combined_none_closed) / combined_none_closed
                if combined_none_closed
                else None
            ),
        },
        "track_f_danzer_applicability": danzer_pilot,
        "track_h_verifier_profiling": {
            "total_verified_certs_across_pilot": total_verified_certs,
            "all_passed_100pct": all(r["verification"]["integrity_ok"] for r in all_runs),
            "by_stage": stage_latency,
        },
        "full_space_projections_m8a": projections,
    }

    out_json = pathlib.Path("results/m8a_residual_pilot.json")
    out_json.write_text(json.dumps(pilot_out, indent=2) + "\n", encoding="utf-8")
    print(f"[Done] Wrote {out_json} (total verified certs: {total_verified_certs})", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
