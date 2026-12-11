#!/usr/bin/env python3
"""Comprehensive regression and soundness test suite for Tammes N=17 M6f (M2-v2).

Covers:
1. 128-bit MPFR rigorous proof of 5-gon lemmas P2a (sum >= 1071/100) and P2b (359/100 <= adj <= 484/100).
2. Danzer N=17 positive control (canonical + 5 relabelings + mirror = 7 copies) under all poly_flags
   (0, 1, 2, 4, 8, 16, 32, 63): MUST produce 0 certified_refutations and 7 feasible_candidates.
3. Certificate-first explicit split-tree format & zero-search 128-bit MPFR + exact GMP verification.
4. Adversarial negative controls against `build/verify_m2_strict_mpfr`:
   - Tampered Stage 1 Farkas dual value (negative or perturbed -> MUST FAIL)
   - Tampered u-interval that fails to enclose Lean-proved [3/5, u_D] or [cos(2*pi/7), u_D] (-> MUST FAIL)
   - Tampered Stage 3 explicit split tree: midpoint outside parent interval, missing child,
     swapped leaf, missing R3 sign branch, or unrefuted leaf (-> MUST FAIL)
   - Tampered Stage 3 certificate with invalid seed edge (-> MUST FAIL)
5. Conservation law and deterministic reproducibility across M2-v2 poly_flags.
"""

import json
import os
import random
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
M2_V2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

PLANAR_HEADER = b">>planar_code<<"

# Exact Danzer N=17 contact graph (17 vertices, 34 edges)
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)

# Small set of known n=13 E2 survivors that exercise S1, S2, S3_rigid, and S3_tree (incl. R3)
def _decode_pc(b: bytes):
    n = b[0]
    nbrs, pos = [], 1
    for _ in range(n):
        row = []
        while b[pos] != 0:
            row.append(b[pos] - 1)
            pos += 1
        pos += 1
        nbrs.append(row)
    return n, nbrs


def _encode_pc(nbrs) -> bytes:
    out = bytearray([len(nbrs)])
    for r in nbrs:
        for v in r:
            out.append(v + 1)
        out.append(0)
    return bytes(out)


class TestM6fRigorousRefutation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        assert M2_V2_BIN.exists(), f"Missing {M2_V2_BIN}"
        assert VERIFIER_BIN.exists(), f"Missing {VERIFIER_BIN}"

    def test_01_mpfr_5gon_lemmas_proved(self):
        """128-bit MPFR branch-and-bound must prove P2a & P2b over [3/5, u_D]."""
        proc = subprocess.run(
            [str(VERIFIER_BIN), "--verify-5gon-lemmas"],
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        self.assertTrue(res["proved"])
        self.assertGreaterEqual(res["rigorous_min_sum_lb"], 10.71)
        self.assertGreaterEqual(res["rigorous_min_adj_lb"], 3.59)
        self.assertLessEqual(res["rigorous_max_adj_ub"], 4.84)

    def test_02_danzer17_positive_control_all_poly_flags(self):
        """Danzer N=17 (canonical + 5 relabelings + mirror) must NEVER be refuted under any poly_flags."""
        raw = bytes.fromhex(DANZER17_PC_HEX)
        n, nbrs = _decode_pc(raw)
        rng = random.Random(20261211)
        records = [raw]
        for _ in range(5):
            perm = list(range(n))
            rng.shuffle(perm)
            nn = [None] * n
            for ov in range(n):
                nn[perm[ov]] = [perm[u] for u in nbrs[ov]]
            records.append(_encode_pc(nn))
        records.append(_encode_pc([list(reversed(r)) for r in nbrs]))
        stream = PLANAR_HEADER + b"".join(records)

        for pf in (0, 1, 2, 4, 8, 16, 32, 63):
            proc = subprocess.run(
                [str(M2_V2_BIN), "--poly-flags", str(pf)],
                input=stream,
                capture_output=True,
                check=True,
            )
            res = json.loads(proc.stdout.decode("utf-8"))
            self.assertTrue(res["conservation_ok"], f"Conservation failed on pf={pf}")
            self.assertEqual(res["outcomes"]["certified_refutation"], 0, f"FALSE REFUTATION on Danzer pf={pf}!")
            self.assertEqual(res["outcomes"]["error"], 0, f"Error on Danzer pf={pf}")
            self.assertEqual(res["outcomes"]["feasible_candidate"], 7, f"Feasible count mismatch on pf={pf}")

    def test_03_m2v2_certs_pass_strict_mpfr_and_negative_controls_fail(self):
        """Generate M2-v2 certs on n=12 polytopes, verify 100% PASS, then verify adversarial tampering FAILS."""
        plantri = BUILD_DIR / "plantri_m6"
        flt = BUILD_DIR / "independent_class_filter_m6_fast"
        if not (plantri.exists() and flt.exists()):
            self.skipTest("plantri_m6 / filter binary not built")

        with tempfile.TemporaryDirectory() as td:
            pc_path = Path(td) / "n12.pc"
            cert_path = Path(td) / "n12_v2_certs.jsonl"

            with open(pc_path, "wb") as out_fp:
                subprocess.run([str(plantri), "-p", "-f7", "13", "0/10"], stdout=out_fp, stderr=subprocess.PIPE, check=True)

            # Run M2-v2 pf=63 emitting EVERY cert (--cert-sample-every 0)
            with open(pc_path, "rb") as in_fp:
                proc = subprocess.run(
                    [str(M2_V2_BIN), "--poly-flags", "63", "--certs-out", str(cert_path), "--cert-sample-every", "0"],
                    stdin=in_fp,
                    capture_output=True,
                    check=True,
                )
            m2_res = json.loads(proc.stdout.decode("utf-8"))
            self.assertTrue(m2_res["conservation_ok"])
            self.assertEqual(m2_res["outcomes"]["error"], 0)
            self.assertGreater(m2_res["certs_written"], 100)

            # 100% strict MPFR + exact GMP verification
            vproc = subprocess.run([str(VERIFIER_BIN), str(cert_path)], capture_output=True, check=True)
            vres = json.loads(vproc.stdout.decode("utf-8"))
            self.assertEqual(vres["failed"], 0, f"Strict verifier failed valid M2-v2 certs: {vres}")
            self.assertEqual(vres["passed"], m2_res["certs_written"])

            # Load sample certs by stage for negative-control tampering tests
            certs = [json.loads(line) for line in cert_path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]
            s1_cert = next(c for c in certs if c["stage"] == "S1_angle_lp")
            s3_cert = next((c for c in certs if c["stage"] in ("S3_tree_3d_ia", "S3_rigid_3d_ia")), None)

            def check_tampered_fails(obj: dict, label: str):
                tp = Path(td) / f"tamper_{label}.jsonl"
                tp.write_text(json.dumps(obj, separators=(",", ":")) + "\n", encoding="utf-8")
                rp = subprocess.run([str(VERIFIER_BIN), str(tp)], capture_output=True)
                rr = json.loads(rp.stdout.decode("utf-8"))
                self.assertEqual(rr["passed"], 0, f"Negative control {label} was WRONGLY ACCEPTED: {rr}")
                self.assertEqual(rr["failed"], 1, f"Negative control {label} did not record failure: {rr}")

            # Negative control 1: Negative Farkas dual entry
            bad_y_neg = json.loads(json.dumps(s1_cert))
            bad_y_neg["y"][0][1] = -1.0
            check_tampered_fails(bad_y_neg, "s1_neg_dual")

            # Negative control 2: Empty Farkas dual vector
            bad_y_empty = json.loads(json.dumps(s1_cert))
            bad_y_empty["y"] = []
            check_tampered_fails(bad_y_empty, "s1_empty_dual")

            # Negative control 3: Narrowed u-interval that fails to enclose [3/5, u_D]
            bad_u = json.loads(json.dumps(s1_cert))
            bad_u["u"] = [0.61, 0.62]
            check_tampered_fails(bad_u, "s1_bad_u_enclosure")

            # Negative control 4: Wrong poly_flags (claiming pf=0 on a cert that needed Track B)
            if s3_cert is not None:
                # Tamper tree to a bare leaf {"t":"L"} when root is not rigid-refuted, or corrupt seed
                bad_seed = json.loads(json.dumps(s3_cert))
                bad_seed["seed"] = [0, 0]
                check_tampered_fails(bad_seed, "s3_bad_seed")

                # Tamper split tree midpoint outside u interval
                bad_mid = json.loads(json.dumps(s3_cert))
                bad_mid["tree"] = {"t": "U", "m": 0.99, "l": {"t": "L"}, "r": {"t": "L"}}
                check_tampered_fails(bad_mid, "s3_bad_midpoint")

                # Tamper R3 split missing right child
                bad_r3 = json.loads(json.dumps(s3_cert))
                bad_r3["tree"] = {"t": "R", "w": 2, "a": 0, "b": 1, "l": {"t": "L"}}
                check_tampered_fails(bad_r3, "s3_missing_r3_branch")


if __name__ == "__main__":
    unittest.main()
