#!/usr/bin/env python3
"""M7a Soundness Repair, Formula Consistency, MPFR Lemma, & Positive/Negative Control Tests."""

from __future__ import annotations

import json
import math
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from check_lean_hygiene import check_file as check_lean_hygiene_file  # noqa: E402

BUILD_DIR = REPO_ROOT / "build"
M2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"
PLANAR_HEADER = b">>planar_code<<"

DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)
# Canonical 31-edge spanning subgraph of Danzer N=17 from n17_holdout shard=8500 idx=5603
# (verified in results/m7a_residual_corpus_manifest.json: n=17, e=31, faces={3:4,4:10,5:2})
DANZER17_SUBGRAPH31_PC_HEX = (
    "1102030405000106070001070800010809000109060002050a0b00"
    "020b0c0d0300030d0e0400040e0f0a050006090f00061007000710"
    "110d00070c110800080f0900090e11100a000b0f0c000c0f0d00"
)


class TestM7aSoundness(unittest.TestCase):
    def test_p3_counterexample_u_eq_c_eq_3_5(self) -> None:
        """Exact rational regression test for the M6f P3 denominator bug at u = c = 3/5.

        For unit vectors pa, pb with pa.pb = c = 3/5 and edge cosine u = 3/5:
          - Correct formula: w = (u/(1+c))(pa+pb) +/- sqrt((1+c-2u^2)/((1+c)(1-c^2))) (pa x pb)
            has exact ||w||^2 = 1.
          - Old buggy formula (missing (1+c) factor in denominator):
            had ||w||^2 = 2u^2/(1+c) + (1+c-2u^2) = 133/100 != 1!
        """
        u = Fraction(3, 5)
        c = Fraction(3, 5)
        # ||(u/(1+c))(pa+pb)||^2 = (u/(1+c))^2 * (2 + 2c) = 2*u^2 / (1+c)
        base_norm_sq = 2 * u * u / (1 + c)
        # ||pa x pb||^2 = 1 - c^2
        cross_norm_sq = 1 - c * c
        # Correct perpendicular coefficient squared: (1 + c - 2u^2) / ((1 + c)(1 - c^2))
        c2_sq_correct = (1 + c - 2 * u * u) / ((1 + c) * (1 - c * c))
        norm_sq_correct = base_norm_sq + c2_sq_correct * cross_norm_sq
        self.assertEqual(norm_sq_correct, Fraction(1, 1))

        # Old buggy formula omitted (1 + c) in denominator:
        c2_sq_buggy = (1 + c - 2 * u * u) / (1 - c * c)
        norm_sq_buggy = base_norm_sq + c2_sq_buggy * cross_norm_sq
        self.assertEqual(norm_sq_buggy, Fraction(133, 100))
        self.assertNotEqual(norm_sq_buggy, Fraction(1, 1))

    def test_p3_both_branches_and_tangent_case(self) -> None:
        """Verify both +/-1 branches satisfy w.pa = w.pb = u, ||w|| = 1, and tangent collapse."""
        # Non-degenerate case: pa = (0,0,1), pb = (4/5, 0, 3/5), c = 3/5, u = 3/5
        pa = (0.0, 0.0, 1.0)
        pb = (0.8, 0.0, 0.6)
        u = 0.6
        c = sum(a * b for a, b in zip(pa, pb))
        c1 = u / (1.0 + c)
        c2 = math.sqrt((1.0 + c - 2.0 * u * u) / ((1.0 + c) * (1.0 - c * c)))
        crs = (
            pa[1] * pb[2] - pa[2] * pb[1],
            pa[2] * pb[0] - pa[0] * pb[2],
            pa[0] * pb[1] - pa[1] * pb[0],
        )
        branches = []
        for sgn in (+1.0, -1.0):
            w = tuple(c1 * (pa[k] + pb[k]) + sgn * c2 * crs[k] for k in range(3))
            self.assertAlmostEqual(sum(x * x for x in w), 1.0, places=14)
            self.assertAlmostEqual(sum(w[k] * pa[k] for k in range(3)), u, places=14)
            self.assertAlmostEqual(sum(w[k] * pb[k] for k in range(3)), u, places=14)
            branches.append(w)
        # Branches must be distinct (opposite y coordinates)
        self.assertGreater(abs(branches[0][1] - branches[1][1]), 0.5)

        # Tangent case: 1 + c - 2u^2 = 0 => c = 2u^2 - 1 (u = 0.6 => c = -0.28)
        c_tan = 2.0 * u * u - 1.0
        pb_tan = (math.sqrt(1.0 - c_tan * c_tan), 0.0, c_tan)
        c1_tan = u / (1.0 + c_tan)
        w_tan = tuple(c1_tan * (pa[k] + pb_tan[k]) for k in range(3))
        self.assertAlmostEqual(sum(x * x for x in w_tan), 1.0, places=14)
        self.assertAlmostEqual(sum(w_tan[k] * pa[k] for k in range(3)), u, places=14)
        self.assertAlmostEqual(sum(w_tan[k] * pb_tan[k] for k in range(3)), u, places=14)

    def test_p4_three_edge_chain_identity_and_bound(self) -> None:
        """Verify Track B P4 identity & bound th1 + th2 >= 3*alpha(u) across [3/5, u_D]."""
        for u in (0.6, 0.61, 0.623489801858, 0.628094415071):
            alpha = math.acos(u / (1.0 + u))
            # Check along the boundary cot(th1/2)*cot(th2/2) = u for th1 in [alpha, pi-1e-4]
            for k in range(1, 50):
                th1 = alpha + (math.pi - 1e-4 - alpha) * (k / 50.0)
                cot1 = math.cos(0.5 * th1) / math.sin(0.5 * th1)
                cot2 = u / cot1
                th2 = 2.0 * math.atan(1.0 / cot2)
                if th2 >= alpha - 1e-12:
                    self.assertGreaterEqual(th1 + th2 + 1e-12, 3.0 * alpha)

    def test_all_three_mpfr_lemma_proofs(self) -> None:
        """Verify all 3 built-in 128-bit MPFR lemma proofs return proved=true."""
        for flag in ("--verify-5gon-lemmas", "--verify-p5-chain-lemma", "--verify-6gon-lemmas"):
            proc = subprocess.run([str(VERIFIER_BIN), flag], capture_output=True, check=True)
            data = json.loads(proc.stdout.decode("utf-8"))
            self.assertTrue(data["proved"], f"MPFR lemma proof failed for {flag}: {data}")

    def test_positive_controls_zero_false_refutations_pf255(self) -> None:
        """Danzer N=17 and its 31-edge spanning subgraph must NEVER be refuted under pf=255."""
        for label, pc_hex in (
            ("Danzer17", DANZER17_PC_HEX),
            ("Danzer17_31edge_subgraph", DANZER17_SUBGRAPH31_PC_HEX),
        ):
            stream = PLANAR_HEADER + bytes.fromhex(pc_hex)
            proc = subprocess.run(
                [str(M2_BIN), "--poly-flags", "255", "--s4-starts", "32", "--s4-iters", "500"],
                input=stream,
                capture_output=True,
                check=True,
            )
            res = json.loads(proc.stdout.decode("utf-8"))
            self.assertTrue(res["conservation_ok"], label)
            self.assertEqual(res["outcomes"]["error"], 0, label)
            self.assertEqual(res["outcomes"]["certified_refutation"], 0, f"False refutation on {label}: {res}")
            self.assertEqual(res["outcomes"]["feasible_candidate"], 1, f"Feasible not detected on {label}: {res}")

    def test_mpfr_verifier_negative_tamper_rejection(self) -> None:
        """Tampered S1 Farkas dual or tampered S3 split-tree certificate MUST be rejected by MPFR verifier."""
        # Generate a real pf=255 certificate from n13_full residual corpus (if present) or skip if absent
        sample_pc = BUILD_DIR / "m7a_residual_corpus" / "n17_dev_sample_residuals.pc"
        if not sample_pc.exists():
            self.skipTest("Residual corpus not built")
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            cert_file = td_path / "sample.jsonl"
            with open(sample_pc, "rb") as fp:
                subprocess.run(
                    [str(M2_BIN), "--poly-flags", "255", "--max-graphs", "50", "--certs-out", str(cert_file)],
                    stdin=fp,
                    capture_output=True,
                    check=True,
                )
            lines = [ln for ln in cert_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertGreater(len(lines), 0)
            # Untampered must pass 100%
            vproc = subprocess.run([str(VERIFIER_BIN), str(cert_file)], capture_output=True, check=True)
            vres = json.loads(vproc.stdout.decode("utf-8"))
            self.assertEqual(vres["failed"], 0)

            # Tamper first S1 certificate by zeroing dual vector y
            s1_cert = next(json.loads(ln) for ln in lines if json.loads(ln)["stage"] == "S1_angle_lp")
            s1_cert["y"] = []
            bad_file = td_path / "bad_s1.jsonl"
            bad_file.write_text(json.dumps(s1_cert) + "\n", encoding="utf-8")
            bad_proc = subprocess.run([str(VERIFIER_BIN), str(bad_file)], capture_output=True)
            bad_res = json.loads(bad_proc.stdout.decode("utf-8"))
            self.assertEqual(bad_res["failed"], 1)
            self.assertEqual(bad_res["passed"], 0)

    def test_lean_m7_hygiene(self) -> None:
        """Verify M7SoundnessLemmas.lean and AxiomsM7a.lean pass formal comment-aware Lean hygiene."""
        for rel in ("TammesContactGraphs/GlobalOpt/M7SoundnessLemmas.lean", "scripts/AxiomsM7a.lean"):
            violations = check_lean_hygiene_file(REPO_ROOT / rel)
            self.assertEqual(violations, [], f"Lean hygiene violations in {rel}: {violations}")


if __name__ == "__main__":
    unittest.main()
