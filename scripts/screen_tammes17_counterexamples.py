#!/usr/bin/env python3
"""Bounded numerical falsification screening for Tammes N = 17 (M5 Task 4).

Epistemic status: NUMERICAL EVIDENCE ONLY — used strictly for bounded counterexample
screening (attempting to find a 17-point configuration beating Danzer's t_D) and NEVER
used to prune any candidate graph or configuration from L_17(n).

Usage:
  ./scripts/run_in_shared_cgroup.sh --telemetry-out results/m5_screening_telemetry.json -- python3 scripts/screen_tammes17_counterexamples.py
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[1]
RESULTS_PATH = ROOT / "results" / "m5_screening_summary.json"


def exact_danzer_uD_angle_deg() -> tuple[float, float]:
    """Compute u_D and t_D = arccos(u_D) in degrees to double precision by bisection."""
    # P_17(u) = 4u^10 - 92u^9 + 24u^8 + 128u^7 - 58u^6 - 78u^5 + 35u^4 + 32u^3 - 4u^2 - 6u - 1
    def p17(u: Fraction) -> Fraction:
        c = [-1, -6, -4, 32, 35, -78, -58, 128, 24, -92, 4]
        val = Fraction(0)
        for coef in reversed(c):
            val = val * u + coef
        return val

    lo = Fraction(157, 250)
    hi = Fraction(629, 1000)
    for _ in range(80):
        mid = (lo + hi) / 2
        if p17(mid) <= 0:
            lo = mid
        else:
            hi = mid
    u_val = float((lo + hi) / 2)
    return u_val, math.degrees(math.acos(u_val))


def load_danzer_baseline_coords() -> np.ndarray:
    """Reconstruct Danzer X_D numerically via the M4 verifier helper or symmetric C2v params."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import verify_danzer17_algebra as vda  # type: ignore

    u_f = vda.bisect_uD(120)
    pts_f = vda.exact_points(u_f)
    pts = np.array([[float(c) for c in p] for p in pts_f], dtype=np.float64)
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    return pts


def min_pairwise_angle_deg(pts: np.ndarray) -> float:
    dots = pts @ pts.T
    iu = np.triu_indices(pts.shape[0], k=1)
    max_dot = float(np.clip(dots[iu].max(), -1.0, 1.0))
    return math.degrees(math.acos(max_dot))


def riesz_lbfgs_polish(pts0: np.ndarray, powers: tuple[float, ...] = (12.0, 48.0, 160.0)) -> np.ndarray:
    pts = pts0.copy()
    iu = np.triu_indices(17, k=1)

    for p in powers:
        # Smoothly minimize log(sum_{i<j} exp(p * <x_i, x_j>)) over normalized points
        def obj_and_grad(flat: np.ndarray) -> tuple[float, np.ndarray]:
            X = flat.reshape(17, 3)
            norms = np.linalg.norm(X, axis=1, keepdims=True)
            U = X / norms
            D = U @ U.T
            vals = D[iu]
            m = float(vals.max())
            exp_v = np.exp(p * (vals - m))
            s = float(exp_v.sum())
            f = m + math.log(s) / p
            W = np.zeros((17, 17), dtype=np.float64)
            W[iu] = exp_v / s
            W = W + W.T
            # Gradient w.r.t. U is W @ U
            gU = W @ U
            # Project onto tangent space via (I - U U^T) / norms
            proj = gU - np.sum(gU * U, axis=1, keepdims=True) * U
            gX = proj / norms
            return f, gX.ravel()

        res = minimize(
            obj_and_grad,
            pts.ravel(),
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": 180, "ftol": 1e-13, "gtol": 1e-10},
        )
        pts = res.x.reshape(17, 3)
        pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    return pts


def slsqp_polish(pts0: np.ndarray) -> np.ndarray:
    """Direct minimax SLSQP polish in ℝ^{51+1} near a converged candidate."""
    iu = np.triu_indices(17, k=1)
    x0 = np.concatenate([pts0.ravel(), [float(np.max((pts0 @ pts0.T)[iu]))]])

    def obj(v: np.ndarray) -> float:
        return float(v[-1])

    def cons_norms(v: np.ndarray) -> np.ndarray:
        X = v[:-1].reshape(17, 3)
        return np.sum(X * X, axis=1) - 1.0

    def cons_dots(v: np.ndarray) -> np.ndarray:
        X = v[:-1].reshape(17, 3)
        D = X @ X.T
        return v[-1] - D[iu]

    res = minimize(
        obj,
        x0,
        method="SLSQP",
        constraints=[
            {"type": "eq", "fun": cons_norms},
            {"type": "ineq", "fun": cons_dots},
        ],
        options={"maxiter": 80, "ftol": 1e-12},
    )
    pts = res.x[:-1].reshape(17, 3)
    norms = np.linalg.norm(pts, axis=1, keepdims=True)
    if np.all(norms > 0.5):
        pts /= norms
        return pts
    return pts0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--random-starts", type=int, default=60)
    parser.add_argument("--perturbed-starts", type=int, default=20)
    parser.add_argument("--seed", type=int, default=20261208)
    args = parser.parse_args()

    t0 = time.monotonic()
    rng = np.random.default_rng(args.seed)
    uD, tD_deg = exact_danzer_uD_angle_deg()
    xd = load_danzer_baseline_coords()
    xd_deg = min_pairwise_angle_deg(xd)

    best_random_deg = 0.0
    best_perturbed_deg = 0.0
    all_angles: list[dict] = []

    for idx in range(args.perturbed_starts):
        eps = [0.005, 0.02, 0.05, 0.12][idx % 4]
        p0 = xd + eps * rng.normal(size=(17, 3))
        p0 /= np.linalg.norm(p0, axis=1, keepdims=True)
        p1 = riesz_lbfgs_polish(p0)
        p2 = slsqp_polish(p1)
        ang = min_pairwise_angle_deg(p2)
        best_perturbed_deg = max(best_perturbed_deg, ang)
        all_angles.append({"kind": "perturbed_danzer", "idx": idx, "eps": eps, "angle_deg": ang})

    for idx in range(args.random_starts):
        p0 = rng.normal(size=(17, 3))
        p0 /= np.linalg.norm(p0, axis=1, keepdims=True)
        p1 = riesz_lbfgs_polish(p0)
        p2 = slsqp_polish(p1)
        ang = min_pairwise_angle_deg(p2)
        best_random_deg = max(best_random_deg, ang)
        all_angles.append({"kind": "uniform_random", "idx": idx, "angle_deg": ang})

    overall_best_deg = max(best_perturbed_deg, best_random_deg)
    strictly_beats_danzer = overall_best_deg > tD_deg + 1e-7
    elapsed = time.monotonic() - t0

    top5 = sorted(all_angles, key=lambda d: d["angle_deg"], reverse=True)[:5]
    summary = {
        "mission": "tammes-17-M5-task4",
        "epistemic_status": "NUMERICAL_EVIDENCE_ONLY_FALSIFICATION_SCREENING_NEVER_USED_FOR_PRUNING",
        "seed": args.seed,
        "random_starts": args.random_starts,
        "perturbed_starts": args.perturbed_starts,
        "elapsed_sec": round(elapsed, 3),
        "danzer_uD": uD,
        "danzer_tD_deg": tD_deg,
        "danzer_reconstructed_min_angle_deg": xd_deg,
        "best_perturbed_angle_deg": best_perturbed_deg,
        "best_random_angle_deg": best_random_deg,
        "overall_best_angle_deg": overall_best_deg,
        "margin_vs_tD_deg": overall_best_deg - tD_deg,
        "strictly_beats_danzer_1e_7": strictly_beats_danzer,
        "top5_trials": top5,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(summary, indent=2) + "\n")

    print(
        f"Screened {args.perturbed_starts} perturbed + {args.random_starts} random starts "
        f"in {elapsed:.2f}s: overall_best={overall_best_deg:.9f} deg vs t_D={tD_deg:.9f} deg "
        f"(beats={strictly_beats_danzer})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
