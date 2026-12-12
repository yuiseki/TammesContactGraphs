#!/usr/bin/env python3
"""M7c Track G — Controlled 5-Way Ablation, Unseen Holdout Evaluation & Full-Space Projections.

Outputs: results/m7c_residual_pilot.json
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
CORPUS_DIR = BUILD_DIR / "m7c_residual_corpus_v3"
RESULTS_DIR = REPO_ROOT / "results"

M7B_BIN = BUILD_DIR / "m7b_residual_solver"
M7C_BIN = BUILD_DIR / "m7c_contraction_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

BENCH_FILES = {
    "n16_bench_300": CORPUS_DIR / "n16_m7c_bench_300.pc",
    "n17_bench_300": CORPUS_DIR / "n17_m7c_bench_300.pc",
}

HOLDOUT_FILES = {
    "n16_unseen_holdout_m7c": CORPUS_DIR / "n16_unseen_holdout_m7c_m7b_residuals.pc",
    "n17_unseen_holdout_m7c": CORPUS_DIR / "n17_unseen_holdout_m7c_m7b_residuals.pc",
    "n17_unseen_holdout_m7b": CORPUS_DIR / "n17_unseen_holdout_m7b_m7b_residuals.pc",
}

# M7b baseline full-space remaining residuals (from results/m7b_residual_pilot.json)
M7B_FULL_SPACE_REMAINING = {
    "n13": 107,
    "n14": 1590,
    "n15": 38820,
    "n16": 2114953,
    "n17": 700846,
    "total": 2856316,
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


def run_mpfr_verify(cert_path: Path, max_certs: int = 0) -> dict:
    cmd = [str(VERIFIER_BIN), str(cert_path)]
    if max_certs > 0:
        cmd += ["--max-certs", str(max_certs)]
    p = subprocess.run(cmd, capture_output=True)
    res = json.loads(p.stdout.decode("utf-8"))
    res["returncode"] = p.returncode
    return res


def main() -> None:
    t_all = time.time()
    total_cpu_sec = 0.0

    # 1. Controlled 5-way paired ablation on n16_bench_300 & n17_bench_300 at 50ms & 250ms
    configs = {
        "M7b": (M7B_BIN, ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26"]),
        "M7c_lp_obbt_only": (M7C_BIN, ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26", "--no-gram", "--no-krawczyk", "--no-mv-ineq"]),
        "M7c_gram_only": (M7C_BIN, ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26", "--no-lp-obbt", "--no-krawczyk", "--no-mv-ineq"]),
        "M7c_kraw_only": (M7C_BIN, ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26", "--no-lp-obbt", "--no-gram"]),
        "M7c_full": (M7C_BIN, ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26"]),
    }

    from concurrent.futures import ThreadPoolExecutor

    ablation: dict = {}
    ablation_jobs = []
    for bname, bpath in BENCH_FILES.items():
        ablation[bname] = {"sha256": sha256_file(bpath), "budgets": {"50ms": {}, "250ms": {}}}
        for ms in (50, 250):
            for cname, (cbin, cargs) in configs.items():
                ablation_jobs.append((bname, bpath, ms, cname, cbin, cargs))

    def _run_ablation_job(job):
        bname, bpath, ms, cname, cbin, cargs = job
        res = run_solver(cbin, bpath, cargs + ["--max-graph-ms", str(ms)])
        return bname, ms, cname, res

    with ThreadPoolExecutor(max_workers=4) as ex:
        for bname, ms, cname, res in ex.map(_run_ablation_job, ablation_jobs):
            total_cpu_sec += float(res.get("cpu_sec", 0.0))
            n_in = res["total_input"]
            n_cl = res["certified_closed"]
            ablation[bname]["budgets"][f"{ms}ms"][cname] = {
                "total_input": n_in,
                "certified_closed": n_cl,
                "closure_rate": round(n_cl / n_in, 6) if n_in else 0.0,
                "unresolved": res["unresolved"],
                "error": res["error"],
                "stages": res["stages"],
                "contraction_stats": res.get("contraction_stats", {"total_bnb_nodes": res.get("total_bnb_nodes", 0)}),
                "timing_ms": res["timing_ms"],
                "cpu_sec": res["cpu_sec"],
            }
            print(f"[ablation] {bname} {ms}ms {cname:18s}: closed={n_cl:3d}/{n_in} ({100*n_cl/n_in:5.1f}%) cpu={res['cpu_sec']:.2f}s", flush=True)

    # 2. Disjoint Unseen Holdout Evaluation (frozen M7c_full at 100ms, 8192 nodes) + 100% MPFR verification on audited sample
    holdout_results: dict = {}
    with tempfile.TemporaryDirectory() as td:
        def _run_holdout(item):
            hname, hpath = item
            cert_file = Path(td) / f"{hname}_certs.jsonl"
            res = run_solver(
                M7C_BIN, hpath,
                ["--poly-flags", "511", "--max-bnb-nodes", "8192", "--max-depth", "26", "--max-graph-ms", "100"],
                cert_out=cert_file,
            )
            v_res = run_mpfr_verify(cert_file, max_certs=100)
            return hname, hpath, res, v_res

        valid_holdouts = [(k, v) for k, v in HOLDOUT_FILES.items() if v.is_file()]
        with ThreadPoolExecutor(max_workers=3) as ex:
            for hname, hpath, res, v_res in ex.map(_run_holdout, valid_holdouts):
                total_cpu_sec += float(res.get("cpu_sec", 0.0))
                total_cpu_sec += float(v_res.get("total_verify_ms", 0.0)) / 1000.0
                n_in = res["total_input"]
                n_cl = res["certified_closed"]
                holdout_results[hname] = {
                    "sha256": sha256_file(hpath),
                    "budget": {"max_graph_ms": 100, "max_bnb_nodes": 8192, "max_depth": 26},
                    "total_input": n_in,
                    "certified_closed": n_cl,
                    "closure_rate": round(n_cl / n_in, 6) if n_in else 0.0,
                    "unresolved": res["unresolved"],
                    "error": res["error"],
                    "stages": res["stages"],
                    "contraction_stats": res["contraction_stats"],
                    "timing_ms": res["timing_ms"],
                    "cpu_sec": res["cpu_sec"],
                    "mpfr_audit": v_res,
                }
                print(
                    f"[holdout]  {hname:24s}: closed={n_cl}/{n_in} ({100*n_cl/n_in:5.2f}%) "
                    f"cpu={res['cpu_sec']:.1f}s | MPFR={v_res['passed']}/{v_res['total_checked']} "
                    f"(mean {v_res['mean_ms_per_cert']:.1f}ms/cert)",
                    flush=True,
                )

    # 3. Full-Space Projections (using unseen holdout closure rates)
    r16 = holdout_results["n16_unseen_holdout_m7c"]["closure_rate"]
    r17 = holdout_results["n17_unseen_holdout_m7c"]["closure_rate"]
    rem_n16 = round(M7B_FULL_SPACE_REMAINING["n16"] * (1.0 - r16))
    rem_n17 = round(M7B_FULL_SPACE_REMAINING["n17"] * (1.0 - r17))
    rem_total = M7B_FULL_SPACE_REMAINING["n13"] + M7B_FULL_SPACE_REMAINING["n14"] + M7B_FULL_SPACE_REMAINING["n15"] + rem_n16 + rem_n17
    overall_reduction = 1.0 - (rem_total / M7B_FULL_SPACE_REMAINING["total"])

    # CPU-hour projection for M7c generation + 128-bit MPFR verification over full M7b residual space
    n16_mean_ms = holdout_results["n16_unseen_holdout_m7c"]["timing_ms"]["mean"]
    n17_mean_ms = holdout_results["n17_unseen_holdout_m7c"]["timing_ms"]["mean"]
    n16_v_ms = holdout_results["n16_unseen_holdout_m7c"]["mpfr_audit"]["mean_ms_per_cert"]
    n17_v_ms = holdout_results["n17_unseen_holdout_m7c"]["mpfr_audit"]["mean_ms_per_cert"]

    m7c_gen_cpu_h = (M7B_FULL_SPACE_REMAINING["n16"] * n16_mean_ms + M7B_FULL_SPACE_REMAINING["n17"] * n17_mean_ms) / 3.6e6
    m7c_ver_cpu_h = (M7B_FULL_SPACE_REMAINING["n16"] * r16 * n16_v_ms + M7B_FULL_SPACE_REMAINING["n17"] * r17 * n17_v_ms) / 3.6e6

    # Load Track E Danzer 40-subgraph pilot if present
    danzer_pilot_path = Path("/tmp/m7c_danzer_40_pilot.json")
    danzer_pilot = json.loads(danzer_pilot_path.read_text()) if danzer_pilot_path.is_file() else []

    gate = "GO" if overall_reduction >= 0.90 else ("CONDITIONAL GO" if overall_reduction >= 0.50 else "NO-GO")

    out = {
        "mission": "tammes-17-M7c",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "gate_decision": gate,
        "pilot_cpu_sec": round(total_cpu_sec, 3),
        "pilot_cpu_hours": round(total_cpu_sec / 3600.0, 5),
        "pilot_wall_sec": round(time.time() - t_all, 2),
        "ablation_5way": ablation,
        "unseen_holdout": holdout_results,
        "danzer_40_boundary_pilot": {
            "total_convex_classes": len(danzer_pilot),
            "closed_count": sum(1 for r in danzer_pilot if r.get("closed")),
            "mpfr_verified_count": sum(1 for r in danzer_pilot if r.get("mpfr_ok") is True),
            "classes": danzer_pilot,
        },
        "full_space_projection": {
            "m7b_remaining_baseline": M7B_FULL_SPACE_REMAINING,
            "m7c_unseen_closure_rate_n16": r16,
            "m7c_unseen_closure_rate_n17": r17,
            "m7c_remaining_projected": {
                "n13": M7B_FULL_SPACE_REMAINING["n13"],
                "n14": M7B_FULL_SPACE_REMAINING["n14"],
                "n15": M7B_FULL_SPACE_REMAINING["n15"],
                "n16": rem_n16,
                "n17": rem_n17,
                "total": rem_total,
            },
            "overall_residual_reduction_rate": round(overall_reduction, 6),
            "projected_cpu_hours": {
                "e2_enumeration": 613.1,
                "m7a_m7b_generation_and_verify": 85.4,
                "m7c_generation_100ms": round(m7c_gen_cpu_h, 2),
                "m7c_mpfr_verification": round(m7c_ver_cpu_h, 2),
                "total_estimated_cpu_hours": round(613.1 + 85.4 + m7c_gen_cpu_h + m7c_ver_cpu_h, 2),
            },
        },
    }

    out_path = RESULTS_DIR / "m7c_residual_pilot.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path} | gate={gate} | overall_reduction={100*overall_reduction:.2f}% | rem_total={rem_total:,} | pilot_cpu={total_cpu_sec/3600:.4f} CPU-h")


if __name__ == "__main__":
    main()
