#!/usr/bin/env python3
"""M7b Closure, Soundness, and Tamper-Rejection Test Suite.

Verifies:
1. Track D 128-bit MPFR proof of `cap(6-gon) <= 1` (`--verify-rattler-lemmas`).
2. Track C positive control: 0/36 false refutations on all convex-at-X_D Danzer spanning subgraphs.
3. Track D `S0_rattler_cap` MPFR acceptance on genuine `f7==0 && f6<k` graphs and strict
   rejection on tampered graphs (`n==17`, `f7>0`, or `f6>=k`).
4. Track B `TNODE_LP_LEAF` (`"t":"F"`) and `TNODE_SPLIT_ANG` (`"z":1`) MPFR acceptance
   and strict tamper rejection (mutated dual multiplier or narrowed `u` interval).
5. Track C4 `TNODE_DANZER_BALL` (`"t":"D"`) strict rejection when `stage != S3_danzer_ball_tree`
   or when permutation `sigma` is invalid/wrong.
6. Track F Lean 4 hygiene on `M7bBoundaryAndCert.lean` and `AxiomsM7b.lean`.
"""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
SOLVER_BIN = BUILD_DIR / "m7b_residual_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"
DANZER_36_PC = BUILD_DIR / "danzer_36_convex.pc"
STRAT_500_PC = BUILD_DIR / "m7b_residual_corpus_v2" / "n17_dev_pf255_stratified_500.pc"
N13_RESID_PC = BUILD_DIR / "m7b_residual_corpus_v2" / "n13_full_pf255_residuals.pc"

DANZER_34_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)


class TestM7bClosure(unittest.TestCase):
    def test_track_d_rattler_lemma_mpfr_128bit(self) -> None:
        proc = subprocess.run(
            [str(VERIFIER_BIN), "--verify-rattler-lemmas"],
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertTrue(res["cap_6gon_le_1_proved"])
        self.assertGreater(res["min_perimeter_margin_rad"], 0.49)
        self.assertGreater(res["disjoint_cap_lb_L6_r1_rad"], 14.6)

    def test_track_c_danzer_36_convex_zero_false_refutations(self) -> None:
        self.assertTrue(DANZER_36_PC.is_file(), f"Missing {DANZER_36_PC}")
        proc = subprocess.run(
            [
                str(SOLVER_BIN),
                "--poly-flags", "511",
                "--max-bnb-nodes", "1024",
                "--max-depth", "22",
                "--max-graph-ms", "50",
            ],
            input=DANZER_36_PC.read_bytes(),
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertEqual(res["total_input"], 36)
        self.assertEqual(res["certified_closed"], 0)
        self.assertEqual(res["error"], 0)

    def test_track_d_s0_rattler_cap_cert_and_tamper_rejection(self) -> None:
        self.assertTrue(N13_RESID_PC.is_file(), f"Missing {N13_RESID_PC}")
        with tempfile.TemporaryDirectory() as td:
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

            # Verify emitted certs pass 100% in 128-bit MPFR
            vproc = subprocess.run([str(VERIFIER_BIN), str(cert_path)], capture_output=True, check=True)
            vres = json.loads(vproc.stdout.decode("utf-8"))
            self.assertEqual(vres["failed"], 0)
            self.assertGreaterEqual(vres["by_stage"]["S0_rattler_cap"]["passed"], 700)

            # Tamper test: Danzer n=17 (k=0) falsely claiming S0_rattler_cap MUST FAIL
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

    def test_track_b_lp_leaf_cert_and_tamper_rejection(self) -> None:
        self.assertTrue(STRAT_500_PC.is_file(), f"Missing {STRAT_500_PC}")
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

            # Valid LP-leaf cert must pass 128-bit MPFR + exact GMP mpq_t
            sample_path = Path(td) / "one_lp.jsonl"
            sample_path.write_text(lp_lines[0] + "\n", encoding="utf-8")
            vproc = subprocess.run([str(VERIFIER_BIN), str(sample_path)], capture_output=True, check=True)
            self.assertEqual(json.loads(vproc.stdout.decode("utf-8"))["failed"], 0)

            # Tamper 1: Narrow u interval so it no longer encloses [3/5, u_D] -> MUST FAIL
            tampered_u = re.sub(r'"u":\[[^\]]+\]', '"u":[0.61,0.62]', lp_lines[0], count=1)
            t1_path = Path(td) / "tamper_u.jsonl"
            t1_path.write_text(tampered_u + "\n", encoding="utf-8")
            t1_proc = subprocess.run([str(VERIFIER_BIN), str(t1_path)], capture_output=True)
            self.assertNotEqual(t1_proc.returncode, 0)
            self.assertEqual(json.loads(t1_proc.stdout.decode("utf-8"))["failed"], 1)

            # Tamper 2: Zero out LP dual vector "y":[...] -> MUST FAIL
            tampered_y = re.sub(r'"y":\[\[[^\]]+\](?:,\[[^\]]+\])*\]', '"y":[]', lp_lines[0], count=1)
            t2_path = Path(td) / "tamper_y.jsonl"
            t2_path.write_text(tampered_y + "\n", encoding="utf-8")
            t2_proc = subprocess.run([str(VERIFIER_BIN), str(t2_path)], capture_output=True)
            self.assertNotEqual(t2_proc.returncode, 0)
            self.assertEqual(json.loads(t2_proc.stdout.decode("utf-8"))["failed"], 1)

    def test_track_c4_danzer_ball_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # Forged TNODE_DANZER_BALL inside S3_tree_3d_ia (not allowed) OR with unplaced vertices -> MUST FAIL
            forged = {
                "stage": "S3_tree_3d_ia",
                "pc_hex": DANZER_34_HEX,
                "u": [0.599999999999, 0.628094415072],
                "poly_flags": 511,
                "feedback": 1,
                "seed": [0, 1],
                "tree": {"t": "D", "s": list(range(17))},
            }
            f1 = Path(td) / "forged_d.jsonl"
            f1.write_text(json.dumps(forged) + "\n", encoding="utf-8")
            p1 = subprocess.run([str(VERIFIER_BIN), str(f1)], capture_output=True)
            self.assertNotEqual(p1.returncode, 0)
            self.assertEqual(json.loads(p1.stdout.decode("utf-8"))["failed"], 1)

            # Duplicate permutation index in S3_danzer_ball_tree -> MUST FAIL
            forged2 = dict(forged)
            forged2["stage"] = "S3_danzer_ball_tree"
            forged2["tree"] = {"t": "D", "s": [0] * 17}
            f2 = Path(td) / "forged_d2.jsonl"
            f2.write_text(json.dumps(forged2) + "\n", encoding="utf-8")
            p2 = subprocess.run([str(VERIFIER_BIN), str(f2)], capture_output=True)
            self.assertNotEqual(p2.returncode, 0)
            self.assertEqual(json.loads(p2.stdout.decode("utf-8"))["failed"], 1)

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
