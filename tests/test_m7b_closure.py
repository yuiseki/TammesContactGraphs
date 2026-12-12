#!/usr/bin/env python3
"""M7b Closure, Soundness, and Tamper-Rejection Test Suite (Pre-Merge Repaired).

Verifies:
1. P0 / Track D 128-bit MPFR proof of `cap(6-gon) <= 1` (`--verify-rattler-lemmas`)
   using edge-distance lower bound h(t) = acos(cos(t)/cos(t/2)) and P(h(t), t) > 6t.
2. P1 / Track C1 exact GMP `mpq_t` Danzer root isolation & 128-bit MPFR Gram enclosure
   (`--verify-danzer-gram`), cross-checked against independent exact `fractions.Fraction` X_D.
3. P2 / Track C2 deterministic exact-rational classification of Danzer spanning subgraphs
   (40 convex E2 classes, 0 unknown, SHA-256 match) and 0/40 false refutations under pf=511.
4. P1 / Track C4 positive acceptance of a genuine `S3_danzer_ball_tree` certificate by
   `verify_m2_strict_mpfr`, plus strict rejection of wrong stage, swapped `sigma`, and duplicate `sigma`.
5. Track D `S0_rattler_cap` MPFR acceptance on genuine `f7==0 && f6<k` graphs and strict
   rejection on tampered graphs (`n==17`, `f7>0`, or `f6>=k`).
6. Track B `TNODE_LP_LEAF` (`"t":"F"`) MPFR acceptance and strict tamper rejection
   (narrowed `u` interval or zeroed dual vector `y`).
7. Track F Lean 4 hygiene on `M7bBoundaryAndCert.lean` and `AxiomsM7b.lean`.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
SOLVER_BIN = BUILD_DIR / "m7b_residual_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"
DANZER_CONVEX_PC = BUILD_DIR / "danzer_36_convex.pc"
DANZER_JSON = RESULTS_DIR / "m7b_danzer_subgraphs.json"
STRAT_500_PC = BUILD_DIR / "m7b_residual_corpus_v2" / "n17_dev_pf255_stratified_500.pc"
N13_RESID_PC = BUILD_DIR / "m7b_residual_corpus_v2" / "n13_full_pf255_residuals.pc"

DANZER_34_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import classify_danzer_subgraphs as cds  # noqa: E402


def _build_balanced_u_tree(leaves):
    """Build a balanced binary U-split tree from [(u_lo, u_hi, leaf_dict), ...]."""
    if len(leaves) == 1:
        return leaves[0][2]
    mid_idx = len(leaves) // 2
    m = leaves[mid_idx][0]
    return {
        "t": "U",
        "m": m,
        "l": _build_balanced_u_tree(leaves[:mid_idx]),
        "r": _build_balanced_u_tree(leaves[mid_idx:]),
    }


def _build_genuine_danzer_ball_cert(sigma: list[int] | None = None, stage: str = "S3_danzer_ball_tree") -> dict:
    """Construct a genuine S3_danzer_ball_tree certificate for G_D over [3/5, 628094415072/10^12]."""
    if sigma is None:
        sigma = list(range(17))
    u_lo = 0.599999999999
    u_D = 0.6280944150700216
    u_hi = 0.628094415072
    u_split = u_D - 1e-8

    # Geometric slices on [u_lo, u_D - 1e-8] refuted by 3D-IA ("L" leaves)
    leaves = []
    x = u_lo
    while x < u_split - 1e-12:
        step = max(1e-9, 0.02 * (u_D - x))
        nx = min(u_split, x + step)
        leaves.append((x, nx, {"t": "L"}))
        x = nx

    # Uniform 1e-11 slices on [u_D - 1e-8, u_hi] closed by Danzer Gram-ball ("D" leaves)
    n_d = 1001
    for i in range(n_d):
        a = u_split + (u_hi - u_split) * i / n_d
        b = u_split + (u_hi - u_split) * (i + 1) / n_d
        leaves.append((a, b, {"t": "D", "s": sigma}))

    return {
        "stage": stage,
        "pc_hex": DANZER_34_HEX,
        "u": [u_lo, u_hi],
        "poly_flags": 511,
        "feedback": 1,
        "seed": [6, 14],
        "tree": _build_balanced_u_tree(leaves),
    }


class TestM7bClosure(unittest.TestCase):
    def test_track_d_rattler_lemma_mpfr_128bit(self) -> None:
        proc = subprocess.run(
            [str(VERIFIER_BIN), "--verify-rattler-lemmas"],
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertTrue(res["cap_6gon_le_1_proved"])
        self.assertIn("h(t)=acos(cos(t)/cos(t/2))", res["formula"])
        self.assertGreater(res["min_perimeter_margin_rad"], 0.27)
        self.assertLess(res["max_t_plus_2h_rad"], 3.14159)
        self.assertGreater(res["disjoint_cap_lb_L6_r1_rad"], 14.6)
        self.assertGreater(res["disjoint_cap_lb_L7_r1_rad"], 18.09)

    def test_track_c1_danzer_gram_mpfr_and_exact_xd_enclosure(self) -> None:
        proc = subprocess.run(
            [str(VERIFIER_BIN), "--verify-danzer-gram"],
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertTrue(res["ok"])
        self.assertTrue(res["diag_encloses_1"])
        self.assertTrue(res["gram_01_encloses_uD"])
        self.assertEqual(res["root_method"], "exact_gmp_mpq_bisection_from_Root_lean_JD")
        self.assertLess(res["max_gram_interval_width"], 1e-30)

        # Independent exact rational check matching Root.lean + Coords.lean
        u_qiv, xd_pts = cds.build_exact_danzer_xd_intervals(bisection_steps=50, sqrt_bits=80)
        g01 = cds.qvec_dot(xd_pts[0], xd_pts[1])
        self.assertLessEqual(g01[0], u_qiv[1])
        self.assertGreaterEqual(g01[1], u_qiv[0])
        self.assertLessEqual(Fraction(str(res["u_lo"])), u_qiv[1])
        self.assertGreaterEqual(Fraction(str(res["u_hi"])), u_qiv[0])

    def test_track_c2_danzer_40_convex_zero_false_refutations_and_exact_json(self) -> None:
        self.assertTrue(DANZER_CONVEX_PC.is_file(), f"Missing {DANZER_CONVEX_PC}")
        self.assertTrue(DANZER_JSON.is_file(), f"Missing {DANZER_JSON}")
        meta = json.loads(DANZER_JSON.read_text(encoding="utf-8"))
        for key in (
            "spanning_subgraph_enumeration",
            "isomorphism_classification",
            "e2_eligibility",
            "xd_convexity_exact_rational",
        ):
            self.assertIn(key, meta)
        cvx = meta["xd_convexity_exact_rational"]
        self.assertEqual(cvx["e2_classes_convex"], 40)
        self.assertEqual(cvx["e2_classes_unknown"], 0)
        self.assertEqual(cvx["e2_retained_convex_or_unknown"], 40)

        actual_sha = hashlib.sha256(DANZER_CONVEX_PC.read_bytes()).hexdigest()
        self.assertEqual(actual_sha, cvx["retained_pc_sha256"])

        proc = subprocess.run(
            [
                str(SOLVER_BIN),
                "--poly-flags", "511",
                "--max-bnb-nodes", "1024",
                "--max-depth", "22",
                "--max-graph-ms", "50",
            ],
            input=DANZER_CONVEX_PC.read_bytes(),
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertEqual(res["total_input"], 40)
        self.assertEqual(res["certified_closed"], 0)
        self.assertEqual(res["error"], 0)

    def test_track_c4_danzer_ball_positive_acceptance_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # Positive test: genuine S3_danzer_ball_tree certificate for G_D MUST PASS
            good_cert = _build_genuine_danzer_ball_cert(sigma=list(range(17)), stage="S3_danzer_ball_tree")
            good_path = Path(td) / "good_danzer_ball.jsonl"
            good_path.write_text(json.dumps(good_cert, separators=(",", ":")) + "\n", encoding="utf-8")
            p_good = subprocess.run([str(VERIFIER_BIN), str(good_path)], capture_output=True, check=True)
            res_good = json.loads(p_good.stdout.decode("utf-8"))
            self.assertEqual(res_good["passed"], 1)
            self.assertEqual(res_good["failed"], 0)
            self.assertEqual(res_good["by_stage"]["S3_danzer_ball_tree"]["passed"], 1)

            # Negative 1: same tree under wrong stage S3_tree_3d_ia -> MUST FAIL
            bad_stage = _build_genuine_danzer_ball_cert(sigma=list(range(17)), stage="S3_tree_3d_ia")
            f1 = Path(td) / "bad_stage.jsonl"
            f1.write_text(json.dumps(bad_stage, separators=(",", ":")) + "\n", encoding="utf-8")
            p1 = subprocess.run([str(VERIFIER_BIN), str(f1)], capture_output=True)
            self.assertNotEqual(p1.returncode, 0)
            self.assertEqual(json.loads(p1.stdout.decode("utf-8"))["failed"], 1)

            # Negative 2: mutated permutation sigma (swap 0 and 1) -> MUST FAIL
            swapped = list(range(17))
            swapped[0], swapped[1] = swapped[1], swapped[0]
            bad_perm = _build_genuine_danzer_ball_cert(sigma=swapped, stage="S3_danzer_ball_tree")
            f2 = Path(td) / "bad_perm.jsonl"
            f2.write_text(json.dumps(bad_perm, separators=(",", ":")) + "\n", encoding="utf-8")
            p2 = subprocess.run([str(VERIFIER_BIN), str(f2)], capture_output=True)
            self.assertNotEqual(p2.returncode, 0)
            self.assertEqual(json.loads(p2.stdout.decode("utf-8"))["failed"], 1)

            # Negative 3: duplicate permutation index [0]*17 -> MUST FAIL
            forged_dup = {
                "stage": "S3_danzer_ball_tree",
                "pc_hex": DANZER_34_HEX,
                "u": [0.599999999999, 0.628094415072],
                "poly_flags": 511,
                "feedback": 1,
                "seed": [0, 1],
                "tree": {"t": "D", "s": [0] * 17},
            }
            f3 = Path(td) / "forged_dup.jsonl"
            f3.write_text(json.dumps(forged_dup, separators=(",", ":")) + "\n", encoding="utf-8")
            p3 = subprocess.run([str(VERIFIER_BIN), str(f3)], capture_output=True)
            self.assertNotEqual(p3.returncode, 0)
            self.assertEqual(json.loads(p3.stdout.decode("utf-8"))["failed"], 1)

    def test_track_d_s0_rattler_cap_cert_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # Tamper test (always runs even on clean CI checkout): Danzer n=17 (k=0) MUST FAIL
            bad_path = Path(td) / "bad_s0.jsonl"
            bad_path.write_text(
                json.dumps({"stage": "S0_rattler_cap", "pc_hex": DANZER_34_HEX, "k": 0}) + "\n",
                encoding="utf-8",
            )
            bproc = subprocess.run([str(VERIFIER_BIN), str(bad_path)], capture_output=True)
            self.assertNotEqual(bproc.returncode, 0)
            bres = json.loads(bproc.stdout.decode("utf-8"))
            self.assertEqual(bres["passed"], 0)
            self.assertEqual(bres["failed"], 1)

            if not N13_RESID_PC.is_file():
                return

            cert_path = Path(td) / "n13_certs.jsonl"
            proc = subprocess.run(
                [
                    str(SOLVER_BIN),
                    "--poly-flags", "511",
                    "--max-bnb-nodes", "64",
                    "--max-graph-ms", "5",
                    "--certs-out", str(cert_path),
                ],
                input=N13_RESID_PC.read_bytes(),
                capture_output=True,
                check=True,
            )
            res = json.loads(proc.stdout.decode("utf-8"))
            self.assertGreaterEqual(res["stages"]["S0_rattler_cap"], 700)

            vproc = subprocess.run([str(VERIFIER_BIN), str(cert_path)], capture_output=True, check=True)
            vres = json.loads(vproc.stdout.decode("utf-8"))
            self.assertEqual(vres["failed"], 0)
            self.assertGreaterEqual(vres["by_stage"]["S0_rattler_cap"]["passed"], 700)

    def test_track_b_lp_leaf_cert_and_tamper_rejection(self) -> None:
        if not STRAT_500_PC.is_file():
            self.skipTest(f"Local pilot corpus not present in CI: {STRAT_500_PC}")
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / "strat_certs.jsonl"
            subprocess.run(
                [
                    str(SOLVER_BIN),
                    "--poly-flags", "511",
                    "--max-bnb-nodes", "512",
                    "--max-depth", "20",
                    "--max-graph-ms", "20",
                    "--certs-out", str(cert_path),
                ],
                input=STRAT_500_PC.read_bytes(),
                capture_output=True,
                check=True,
            )
            lines = [ln for ln in cert_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            lp_lines = [ln for ln in lines if '"t":"F"' in ln]
            self.assertGreater(len(lp_lines), 0, "Expected at least one TNODE_LP_LEAF cert")

            sample_path = Path(td) / "one_lp.jsonl"
            sample_path.write_text(lp_lines[0] + "\n", encoding="utf-8")
            vproc = subprocess.run([str(VERIFIER_BIN), str(sample_path)], capture_output=True, check=True)
            self.assertEqual(json.loads(vproc.stdout.decode("utf-8"))["failed"], 0)

            tampered_u = re.sub(r'"u":\[[^\]]+\]', '"u":[0.61,0.62]', lp_lines[0], count=1)
            t1_path = Path(td) / "tamper_u.jsonl"
            t1_path.write_text(tampered_u + "\n", encoding="utf-8")
            t1_proc = subprocess.run([str(VERIFIER_BIN), str(t1_path)], capture_output=True)
            self.assertNotEqual(t1_proc.returncode, 0)
            self.assertEqual(json.loads(t1_proc.stdout.decode("utf-8"))["failed"], 1)

            tampered_y = re.sub(r'"y":\[\[[^\]]+\](?:,\[[^\]]+\])*\]', '"y":[]', lp_lines[0], count=1)
            t2_path = Path(td) / "tamper_y.jsonl"
            t2_path.write_text(tampered_y + "\n", encoding="utf-8")
            t2_proc = subprocess.run([str(VERIFIER_BIN), str(t2_path)], capture_output=True)
            self.assertNotEqual(t2_proc.returncode, 0)
            self.assertEqual(json.loads(t2_proc.stdout.decode("utf-8"))["failed"], 1)

    def test_track_f_lean_hygiene(self) -> None:
        for rel in (
            "TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean",
            "scripts/AxiomsM7b.lean",
        ):
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            text = p.read_text(encoding="utf-8")
            for forbidden in ("sorry", "admit", "native_decide", "axiom ", "/Users/"):
                self.assertNotIn(forbidden, text, f"Forbidden token {forbidden!r} in {rel}")


if __name__ == "__main__":
    unittest.main()
