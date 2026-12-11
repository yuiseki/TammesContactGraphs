#!/usr/bin/env python3
"""Regression & soundness tests for the M6e streaming E2->M2 geometric refutation pilot."""

import json
import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
BUILD_DIR = REPO_ROOT / "build"

sys.path.insert(0, str(SCRIPTS_DIR))
import verify_m2_certificates as vcert  # noqa: E402

PLANAR_HEADER = b">>planar_code<<"

# Exact Danzer N=17 contact graph (17 vertices, 34 edges, 8 triangles, 11 rhombi, u_D ~ 0.628094415071)
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)


def decode_pc_record(raw: bytes):
    n = raw[0]
    nbrs = []
    pos = 1
    for _ in range(n):
        row = []
        while raw[pos] != 0:
            row.append(raw[pos] - 1)
            pos += 1
        pos += 1
        nbrs.append(row)
    return n, nbrs


def encode_pc_record(nbrs) -> bytes:
    out = bytearray([len(nbrs)])
    for row in nbrs:
        for v in row:
            out.append(v + 1)
        out.append(0)
    return bytes(out)


def relabel_pc(raw: bytes, perm, mirror: bool = False) -> bytes:
    n, nbrs = decode_pc_record(raw)
    new_nbrs = [None] * n
    for old_v in range(n):
        row = [perm[u] for u in nbrs[old_v]]
        if mirror:
            row = list(reversed(row))
        new_nbrs[perm[old_v]] = row
    return encode_pc_record(new_nbrs)


class TestM6eGeometricPilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m2_bin = BUILD_DIR / "m2_geometric_refuter"
        cls.plantri_bin = BUILD_DIR / "plantri_m6"
        cls.filter_bin = BUILD_DIR / "independent_class_filter_m6_fast"
        if not cls.m2_bin.exists():
            subprocess.run(
                ["cc", "-O3", "-Wall", "-Wextra", "-o", str(cls.m2_bin),
                 str(SCRIPTS_DIR / "m2_geometric_refuter.c"), "-lm"],
                check=True,
            )

    def test_danzer17_positive_control_relabel_and_mirror(self):
        """Danzer N=17 (canonical + 5 relabelings + mirror) must NEVER be certified refuted."""
        raw = bytes.fromhex(DANZER17_PC_HEX)
        rng = random.Random(20261211)
        records = [raw]
        for _ in range(5):
            perm = list(range(17))
            rng.shuffle(perm)
            records.append(relabel_pc(raw, perm, mirror=False))
        # Mirror reflection (reverses all CW neighbor cycles)
        records.append(relabel_pc(raw, list(range(17)), mirror=True))

        stream = PLANAR_HEADER + b"".join(records)
        with tempfile.TemporaryDirectory() as td:
            feas_path = os.path.join(td, "danzer_feas.jsonl")
            proc = subprocess.run(
                [str(self.m2_bin), "--feasible-out", feas_path],
                input=stream,
                capture_output=True,
                check=True,
            )
            res = json.loads(proc.stdout.decode("utf-8"))
            self.assertEqual(res["total_input"], 7)
            self.assertTrue(res["conservation_ok"])
            self.assertEqual(res["outcomes"]["certified_refutation"], 0)
            self.assertEqual(res["outcomes"]["error"], 0)
            self.assertEqual(res["outcomes"]["feasible_candidate"], 7)

            with open(feas_path, "r", encoding="utf-8") as fp:
                lines = [json.loads(ln) for ln in fp if ln.strip()]
            self.assertEqual(len(lines), 7)
            for item in lines:
                self.assertAlmostEqual(item["u_est"], 0.628094415071, delta=1e-4)

    def test_streaming_e2_m2_n11_and_independent_verification(self):
        """Streaming E2->M2 on n=11 must conserve all 136 graphs and pass 100% cert verification."""
        self.assertTrue(self.plantri_bin.exists() and self.filter_bin.exists())
        with tempfile.TemporaryDirectory() as td:
            certs_path = os.path.join(td, "n11_certs.jsonl")
            p1 = subprocess.Popen([str(self.plantri_bin), "-p", "-f7", "11"],
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            p2 = subprocess.Popen(
                [str(self.filter_bin), "--mode", "production", "--emit-survivors", "-"],
                stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            )
            p1.stdout.close()
            p3 = subprocess.Popen(
                [str(self.m2_bin), "--certs-out", certs_path],
                stdin=p2.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            p2.stdout.close()
            out, err = p3.communicate()
            p2.wait()
            p1.wait()
            self.assertEqual(p3.returncode, 0, msg=err.decode("utf-8", errors="replace"))
            res = json.loads(out.decode("utf-8"))
            self.assertEqual(res["total_input"], 136)
            self.assertTrue(res["conservation_ok"])
            self.assertEqual(res["outcomes"]["error"], 0)
            self.assertGreater(res["outcomes"]["certified_refutation"], 100)

            vres = vcert.verify_file(certs_path)
            self.assertEqual(vres["total_checked"], res["outcomes"]["certified_refutation"])
            self.assertEqual(vres["failed"], 0, msg=str(vres["failures"]))
            self.assertEqual(vres["pass_rate"], 1.0)

    def test_cap_discipline_never_counts_capped_as_certified(self):
        """Tightening B&B cap with --no-s4 must route capped graphs to unresolved, never certified."""
        p1 = subprocess.Popen([str(self.plantri_bin), "-p", "-f7", "11"],
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        p2 = subprocess.Popen(
            [str(self.filter_bin), "--mode", "production", "--emit-survivors", "-"],
            stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        )
        p1.stdout.close()
        pc_bytes, _ = p2.communicate()
        p1.wait()

        r_full = json.loads(
            subprocess.run([str(self.m2_bin), "--max-bnb-nodes", "128", "--no-s4"],
                           input=pc_bytes, capture_output=True, check=True).stdout.decode("utf-8")
        )
        r_cap1 = json.loads(
            subprocess.run([str(self.m2_bin), "--max-bnb-nodes", "1", "--no-s4"],
                           input=pc_bytes, capture_output=True, check=True).stdout.decode("utf-8")
        )
        self.assertTrue(r_full["conservation_ok"])
        self.assertTrue(r_cap1["conservation_ok"])
        self.assertEqual(r_cap1["outcomes"]["uncertified_numerical_rejection"], 0)
        self.assertEqual(r_cap1["outcomes"]["unresolved"], r_cap1["stages"]["S3_3d_ia_bnb"]["capped"])
        self.assertLessEqual(
            r_cap1["outcomes"]["certified_refutation"],
            r_full["outcomes"]["certified_refutation"],
        )

    def test_tampered_certificate_is_rejected_by_verifier(self):
        """Independent verifier must reject corrupted Farkas duals and invalid u intervals."""
        with tempfile.TemporaryDirectory() as td:
            certs_path = os.path.join(td, "n11_certs.jsonl")
            p1 = subprocess.Popen([str(self.plantri_bin), "-p", "-f7", "11"],
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            p2 = subprocess.Popen(
                [str(self.filter_bin), "--mode", "production", "--emit-survivors", "-"],
                stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            )
            p1.stdout.close()
            p3 = subprocess.Popen(
                [str(self.m2_bin), "--certs-out", certs_path],
                stdin=p2.stdout, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            )
            p2.stdout.close()
            p3.communicate()
            p2.wait()
            p1.wait()

            with open(certs_path, "r", encoding="utf-8") as fp:
                first_s1 = next(json.loads(ln) for ln in fp if '"S1_angle_lp"' in ln)

            # 1. Tamper with Farkas dual -> must fail
            bad_y = dict(first_s1)
            bad_y["y"] = [[0, 1.0]]
            ok, _, _ = vcert.verify_certificate_record(bad_y)
            self.assertFalse(ok)

            # 2. Tamper with u interval (shrinking below Lean bound) -> must fail
            bad_u = dict(first_s1)
            bad_u["u"] = [0.625, 0.626]
            ok, _, _ = vcert.verify_certificate_record(bad_u)
            self.assertFalse(ok)

    def test_corrupt_stream_rejected(self):
        """Corrupt header or truncated planar_code must return non-zero exit code."""
        r1 = subprocess.run([str(self.m2_bin)], input=b"NOT_A_HEADER", capture_output=True)
        self.assertNotEqual(r1.returncode, 0)
        r2 = subprocess.run([str(self.m2_bin)], input=PLANAR_HEADER + b"\x0c\x01\x02", capture_output=True)
        self.assertNotEqual(r2.returncode, 0)


if __name__ == "__main__":
    unittest.main()
