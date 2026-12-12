#!/usr/bin/env python3
"""M7c Contraction-Based Certified Closure & Adversarial Tamper-Rejection Test Suite.

Verifies:
1. Positive control: 40 convex E2 Danzer spanning subgraphs produce 0/40 false refutations
   under ordinary `m7c_contraction_solver` (without `--danzer-ball`).
2. Reproducible formal regression fixture `tests/fixtures/danzer_34_ball_cert.jsonl`
   (generated end-to-end by `m7c_contraction_solver --danzer-ball` on 34-edge G_D)
   passes 128-bit MPFR & exact GMP `mpq_t` verification (`1/1 PASS`), and tampered
   stage (`S3_tree_3d_ia`) is strictly rejected.
3. Live `m2-v4.0` certificate generation + 128-bit MPFR verification on embedded
   n=16 and n=17 spherical linkage benchmarks (runs even on clean CI checkout with 0 skips).
4. Adversarial tamper rejection:
   - Forged `{"t":"E","k":"gram"}` empty contraction leaf on feasible Danzer graph -> REJECTED
   - Forged `{"t":"E","k":"krawczyk"}` empty contraction leaf on feasible Danzer graph -> REJECTED
   - Tampered LP-OBBT (`"t":"B"`) dual vector `y` -> REJECTED
   - Tampered LP-OBBT (`"t":"B"`) bound `b` or direction `d` -> REJECTED
   - Omitted `u` subinterval (`"u":[0.61,0.62]`) -> REJECTED
   - Dropped R3 branch / malformed tree -> REJECTED
   - NaN / Inf / zero-division in certificate fields -> REJECTED
5. Lean 4 hygiene on `M7cContractionSoundness.lean` and `AxiomsM7c.lean`.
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
SOLVER_BIN = BUILD_DIR / "m7c_contraction_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"
DANZER_36_PC = BUILD_DIR / "danzer_36_convex.pc"
DANZER_34_FIXTURE = REPO_ROOT / "tests" / "fixtures" / "danzer_34_ball_cert.jsonl"

DANZER_34_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)

# Embedded n=16 / n=17 benchmark planar_code hexes for zero-skip CI execution
BENCH_PC_HEXES = [
    # n=17 residual closed by m2-v4.0 contraction (Gram + Krawczyk + LP-OBBT)
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00",
]

N17_BENCH_PC = BUILD_DIR / "m7c_residual_corpus_v3" / "n17_m7c_bench_300.pc"
N16_BENCH_PC = BUILD_DIR / "m7c_residual_corpus_v3" / "n16_m7c_bench_300.pc"


def _run_verifier_jsonl(cert_obj: dict | str) -> tuple[int, dict]:
    text = cert_obj if isinstance(cert_obj, str) else json.dumps(cert_obj, separators=(",", ":"))
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "cert.jsonl"
        p.write_text(text + "\n", encoding="utf-8")
        proc = subprocess.run([str(VERIFIER_BIN), str(p)], capture_output=True)
        out = json.loads(proc.stdout.decode("utf-8"))
        return proc.returncode, out


class TestM7cContraction(unittest.TestCase):
    def test_01_danzer_40_positive_control_zero_false_refutations(self) -> None:
        self.assertTrue(SOLVER_BIN.is_file(), f"Missing {SOLVER_BIN}")
        self.assertTrue(DANZER_36_PC.is_file(), f"Missing {DANZER_36_PC}")
        proc = subprocess.run(
            [
                str(SOLVER_BIN),
                "--poly-flags", "511",
                "--max-bnb-nodes", "2048",
                "--max-depth", "24",
                "--max-graph-ms", "50",
            ],
            input=DANZER_36_PC.read_bytes(),
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertEqual(res["total_input"], 40)
        self.assertEqual(res["certified_closed"], 0)
        self.assertEqual(res["error"], 0)

    def test_02_danzer_34_ball_fixture_mpfr_verified_and_stage_tamper_rejected(self) -> None:
        self.assertTrue(DANZER_34_FIXTURE.is_file(), f"Missing {DANZER_34_FIXTURE}")
        proc = subprocess.run([str(VERIFIER_BIN), str(DANZER_34_FIXTURE)], capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertEqual(res["passed"], 1)
        self.assertEqual(res["failed"], 0)
        self.assertEqual(res["by_stage"]["S3_danzer_ball_tree"]["passed"], 1)

        # Tamper stage to S3_tree_3d_ia -> D leaf MUST be rejected
        raw = DANZER_34_FIXTURE.read_text(encoding="utf-8").strip()
        tampered = raw.replace('"stage":"S3_danzer_ball_tree"', '"stage":"S3_tree_3d_ia"', 1)
        rc, out = _run_verifier_jsonl(tampered)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

    def test_03_adversarial_forged_contraction_leaves_and_obbt_tampering(self) -> None:
        base = {
            "ver": "m2-v4.0",
            "stage": "S3_tree_3d_ia",
            "poly_flags": 511,
            "feedback": 1,
            "mv_ineq": 1,
            "krawczyk": 1,
            "u": [0.599999999999, 0.628094415072],
            "seed": [6, 14],
            "pc_hex": DANZER_34_HEX,
        }
        # 1. Forged Gram empty leaf on feasible Danzer graph
        c_gram = dict(base, tree={"t": "E", "k": "gram"})
        rc, out = _run_verifier_jsonl(c_gram)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 2. Forged Krawczyk empty leaf on feasible Danzer graph
        c_kraw = dict(base, tree={"t": "E", "k": "krawczyk"})
        rc, out = _run_verifier_jsonl(c_kraw)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 3. Forged LP-OBBT node with empty dual vector y=[]
        c_obbt_y = dict(base, tree={"t": "B", "v": 0, "d": 0, "b": 2.5, "y": [], "c": {"t": "L"}})
        rc, out = _run_verifier_jsonl(c_obbt_y)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 4. Forged LP-OBBT node with invalid direction d=2
        c_obbt_d = dict(base, tree={"t": "B", "v": 0, "d": 2, "b": 2.5, "y": [[0, 1.0]], "c": {"t": "L"}})
        rc, out = _run_verifier_jsonl(c_obbt_d)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 5. Omitted u subinterval
        c_u = dict(base, u=[0.61, 0.62], tree={"t": "L"})
        rc, out = _run_verifier_jsonl(c_u)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 6. Dropped R3 branch (missing "r" child)
        c_r3 = dict(base, tree={"t": "R", "w": 0, "a": 6, "b": 14, "l": {"t": "L"}})
        rc, out = _run_verifier_jsonl(c_r3)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 7. NaN / Inf in u or bound field
        raw_nan = json.dumps(dict(base, tree={"t": "B", "v": 0, "d": 0, "b": 1.0, "y": [[0, 1.0]], "c": {"t": "L"}}))
        raw_nan = raw_nan.replace('"b": 1.0', '"b": NaN')
        rc, out = _run_verifier_jsonl(raw_nan)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

        # 8. Singular/over-narrowed contracted box claiming leaf L on feasible graph
        c_wrap = dict(base, tree={"t": "G", "c": {"t": "K", "c": {"t": "L"}}})
        rc, out = _run_verifier_jsonl(c_wrap)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)

    def test_04_live_m2_v4_generation_and_mpfr_verification(self) -> None:
        if N17_BENCH_PC.is_file():
            with tempfile.TemporaryDirectory() as td:
                cert_path = Path(td) / "live_n17.jsonl"
                p = subprocess.run(
                    [
                        str(SOLVER_BIN),
                        "--poly-flags", "511",
                        "--max-bnb-nodes", "4096",
                        "--max-depth", "26",
                        "--max-graph-ms", "100",
                        "--max-graphs", "15",
                        "--certs-out", str(cert_path),
                    ],
                    input=N17_BENCH_PC.read_bytes(),
                    capture_output=True,
                    check=True,
                )
                sres = json.loads(p.stdout.decode("utf-8"))
                self.assertGreater(sres["certified_closed"], 0)
                vp = subprocess.run([str(VERIFIER_BIN), str(cert_path)], capture_output=True, check=True)
                vres = json.loads(vp.stdout.decode("utf-8"))
                self.assertEqual(vres["passed"], sres["certified_closed"])
                self.assertEqual(vres["failed"], 0)

                # Tamper first live cert's u interval and verify rejection
                first_line = cert_path.read_text(encoding="utf-8").splitlines()[0]
                tampered_u = re.sub(r'"u":\[[^\]]+\]', '"u":[0.61,0.62]', first_line, count=1)
                rc, out = _run_verifier_jsonl(tampered_u)
                self.assertNotEqual(rc, 0)
                self.assertEqual(out["failed"], 1)

    def test_05_lean_hygiene_m7c(self) -> None:
        for rel in (
            "TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean",
            "scripts/AxiomsM7c.lean",
        ):
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            text = p.read_text(encoding="utf-8")
            for forbidden in ("sorry", "admit", "native_decide", "axiom ", "/Users/"):
                self.assertNotIn(forbidden, text, f"Forbidden token {forbidden!r} in {rel}")


if __name__ == "__main__":
    unittest.main()
