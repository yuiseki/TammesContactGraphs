#!/usr/bin/env python3
"""Verification test suite for M6d sound enumeration acceleration (Tracks A-D).

Covers:
1. Exact graph-by-graph canonical survivor-set parity across E0 (M6c reference),
   E1 (fast C filter, audit & production), E2 (plantri_m6 output-time filter +
   independent fast verifier), and E3 (plantri_m6_pruned + -e:MAXE + verifier)
   on n = 8..12 for both max_face = 6 and max_face = 7.
2. Round-trip verification of all emitted survivors through untouched M6c
   reference `independent_class_filter_m6`.
3. Danzer N=17 regression on `independent_class_filter_m6_fast` (audit & prod).
4. Relabeling, mirror reversal, and cyclic rotation invariance for both the
   fast C filter and `compare_m6_survivors.py`.
5. Parallel `res/mod` sharding completeness & zero-duplicate verification.
6. Error/anomaly detection (corrupt header, truncated stream, duplicate/missing
   survivors in comparator).
7. Tightened M6 negative control check in `scripts/verify_lean_ci.sh`.
"""

from __future__ import annotations

import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"

sys.path.insert(0, str(ROOT / "scripts"))
import compare_m6_survivors as cmp_mod  # noqa: E402
from verify_danzer17_m6_regression import (  # noqa: E402
    build_danzer17_rotation_system,
    encode_planar_code,
    relabel_rotation_system,
)

PLANTRI_MD5 = BUILD / "plantri_md5"
PLANTRI_M6 = BUILD / "plantri_m6"
PLANTRI_M6_PRUNED = BUILD / "plantri_m6_pruned"
FILTER_REF = BUILD / "independent_class_filter_m6"
FILTER_FAST = BUILD / "independent_class_filter_m6_fast"


def _run_pipeline(gen_cmd: List[str], flt_cmd: List[str]) -> Dict[str, int]:
    p1 = subprocess.Popen(gen_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p2 = subprocess.Popen(flt_cmd, stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p1.stdout is not None
    p1.stdout.close()
    out2, err2 = p2.communicate()
    err1 = p1.stderr.read() if p1.stderr else b""
    if p1.stderr is not None:
        p1.stderr.close()
    p1.wait()
    if p1.returncode != 0:
        raise AssertionError(f"generator failed (rc={p1.returncode}): {err1.decode(errors='replace')}")
    if p2.returncode != 0:
        raise AssertionError(f"filter failed (rc={p2.returncode}): {err2.decode(errors='replace')}")
    txt = out2.decode("utf-8")
    total_in = int(re.search(r"total_input=(\d+)", txt).group(1))
    pass_all = int(re.search(r"pass_all=(\d+)", txt).group(1))
    c1a_anom = int(re.search(r"c1a_anom=(\d+)", txt).group(1))
    inc_anom = int(re.search(r"inc_sum_anomalies=(\d+)", txt).group(1))
    a1_m = re.search(r"a1_impl_anom=(\d+)", txt)
    a1_anom = int(a1_m.group(1)) if a1_m else 0
    return {
        "total_input": total_in,
        "pass_all": pass_all,
        "c1a_anom": c1a_anom,
        "inc_sum_anomalies": inc_anom,
        "a1_impl_anom": a1_anom,
    }


class TestM6dAcceleration(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        for b in (PLANTRI_MD5, PLANTRI_M6, PLANTRI_M6_PRUNED, FILTER_REF, FILTER_FAST):
            if not b.is_file():
                raise unittest.SkipTest(f"missing compiled binary: {b}")

    def test_exact_graph_level_survivor_parity_e0_e1_e2_e3(self) -> None:
        """Verify exact graph-by-graph canonical survivor-set equality on n=8..12, f=6,7."""
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            for n in (8, 9, 10, 11, 12):
                maxe = (5 * n) // 2
                for max_face in (6, 7):
                    with self.subTest(n=n, max_face=max_face):
                        e0 = _run_pipeline(
                            [str(PLANTRI_MD5), "-p", f"-f{max_face}", str(n)],
                            [str(FILTER_REF), "--max-face", str(max_face)],
                        )
                        self.assertEqual(e0["c1a_anom"], 0)
                        self.assertEqual(e0["inc_sum_anomalies"], 0)

                        emitted: Dict[str, Path] = {}
                        specs: List[Tuple[str, List[str], List[str]]] = [
                            (
                                "E1_audit",
                                [str(PLANTRI_MD5), "-p", f"-f{max_face}", str(n)],
                                [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "audit"],
                            ),
                            (
                                "E1_prod",
                                [str(PLANTRI_MD5), "-p", f"-f{max_face}", str(n)],
                                [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"],
                            ),
                            (
                                "E2",
                                [str(PLANTRI_M6), "-p", f"-f{max_face}", str(n)],
                                [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"],
                            ),
                            (
                                "E3",
                                [str(PLANTRI_M6_PRUNED), "-p", f"-f{max_face}", f"-e:{maxe}", str(n)],
                                [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"],
                            ),
                        ]

                        for label, gcmd, fcmd in specs:
                            out_pc = tmp_path / f"{label}_n{n}_f{max_face}.pc"
                            stats = _run_pipeline(gcmd, fcmd + ["--emit-survivors", str(out_pc)])
                            self.assertEqual(stats["pass_all"], e0["pass_all"], f"{label} count mismatch")
                            self.assertEqual(stats["c1a_anom"], 0)
                            self.assertEqual(stats["inc_sum_anomalies"], 0)
                            self.assertEqual(stats["a1_impl_anom"], 0)
                            if label in ("E2", "E3"):
                                self.assertEqual(stats["total_input"], e0["pass_all"])
                            emitted[label] = out_pc

                        ref_pc = emitted["E1_audit"]
                        for label in ("E1_prod", "E2", "E3"):
                            cmp_res = cmp_mod.compare_files(ref_pc, emitted[label])
                            self.assertTrue(cmp_res["exact_match"], f"canonical mismatch {label}: {cmp_res}")
                            self.assertEqual(cmp_res["ref_total"], e0["pass_all"])
                            self.assertEqual(cmp_res["ref_duplicates"], 0)
                            self.assertEqual(cmp_res["cand_duplicates"], 0)

                        # Round-trip emitted E2/E3 survivors through untouched M6c reference
                        for label in ("E2", "E3"):
                            with emitted[label].open("rb") as fp:
                                proc = subprocess.run(
                                    [str(FILTER_REF), "--max-face", str(max_face)],
                                    stdin=fp,
                                    stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE,
                                    check=True,
                                )
                            txt = proc.stdout.decode("utf-8")
                            rt_in = int(re.search(r"total_input=(\d+)", txt).group(1))
                            rt_pass = int(re.search(r"pass_all=(\d+)", txt).group(1))
                            rt_c1a = int(re.search(r"c1a_anom=(\d+)", txt).group(1))
                            self.assertEqual(rt_in, e0["pass_all"])
                            self.assertEqual(rt_pass, e0["pass_all"])
                            self.assertEqual(rt_c1a, 0)

    def test_danzer_17_regression_fast_filter(self) -> None:
        """Danzer N=17 extremal contact graph MUST survive fast filter in both modes."""
        adj = build_danzer17_rotation_system()
        danzer_pc = encode_planar_code(adj)
        for mode in ("production", "audit"):
            for max_face in (6, 7):
                with self.subTest(mode=mode, max_face=max_face):
                    proc = subprocess.run(
                        [str(FILTER_FAST), "--max-face", str(max_face), "--mode", mode],
                        input=danzer_pc,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        check=True,
                    )
                    txt = proc.stdout.decode("utf-8")
                    self.assertIn("total_input=1", txt)
                    self.assertIn(f"[max_face={max_face}]", txt)
                    self.assertIn("pass_all=1", txt)
                    self.assertIn("c1a_anom=0", txt)
                    self.assertIn("a1_impl_anom=0", txt)
                    self.assertIn("inc_sum_anomalies=0", txt)

    def test_relabeling_mirror_and_cyclic_rotation_invariance(self) -> None:
        """Relabeling, mirror reversal, and cyclic rotations preserve survival & canonical cert."""
        adj = build_danzer17_rotation_system()
        orig_cert = cmp_mod.canonical_planar_certificate(adj)
        n = len(adj)

        rng = random.Random(20261211)
        for trial in range(10):
            perm = list(range(n))
            rng.shuffle(perm)
            rel = relabel_rotation_system(adj, perm)
            if trial % 2 == 1:
                rel = [list(reversed(nbrs)) for nbrs in rel]
            rotated = []
            for nbrs in rel:
                shift = rng.randrange(len(nbrs))
                rotated.append(nbrs[shift:] + nbrs[:shift])

            self.assertEqual(cmp_mod.canonical_planar_certificate(rotated), orig_cert)

            payload = encode_planar_code(rotated)
            proc = subprocess.run(
                [str(FILTER_FAST), "--max-face", "7", "--mode", "production"],
                input=payload,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=True,
            )
            txt = proc.stdout.decode("utf-8")
            self.assertIn("pass_all=1", txt)
            self.assertIn("c1a_anom=0", txt)

    def test_parallel_sharding_exactness_and_zero_duplicates(self) -> None:
        """Parallel `res/mod` sharding of E2 on n=11, f=7 matches unsharded E2 exactly."""
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            unsharded_pc = tmp_path / "unsharded.pc"
            _run_pipeline(
                [str(PLANTRI_M6), "-p", "-f7", "11"],
                [str(FILTER_FAST), "--max-face", "7", "--mode", "production", "--emit-survivors", str(unsharded_pc)],
            )

            mod = 5
            combined_body = bytearray(cmp_mod.PC_HEADER)
            for res in range(mod):
                shard_pc = tmp_path / f"shard_{res}.pc"
                _run_pipeline(
                    [str(PLANTRI_M6), "-p", "-f7", "11", f"{res}/{mod}"],
                    [str(FILTER_FAST), "--max-face", "7", "--mode", "production", "--emit-survivors", str(shard_pc)],
                )
                raw = shard_pc.read_bytes()
                self.assertTrue(raw.startswith(cmp_mod.PC_HEADER))
                combined_body.extend(raw[len(cmp_mod.PC_HEADER):])

            combined_pc = tmp_path / "combined.pc"
            combined_pc.write_bytes(bytes(combined_body))

            cmp_res = cmp_mod.compare_files(unsharded_pc, combined_pc)
            self.assertTrue(cmp_res["exact_match"])
            self.assertEqual(cmp_res["ref_total"], 136)
            self.assertEqual(cmp_res["cand_duplicates"], 0)
            self.assertEqual(cmp_res["missing_from_cand"], 0)
            self.assertEqual(cmp_res["extra_in_cand"], 0)

    def test_error_and_corruption_detection(self) -> None:
        """Verify fast filter and comparator reject corrupt headers, truncated streams, and missing/dup graphs."""
        proc_bad_hdr = subprocess.run(
            [str(FILTER_FAST), "--max-face", "7", "--mode", "production"],
            input=b"NOT_A_HEADER_12345",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertNotEqual(proc_bad_hdr.returncode, 0)

        danzer_pc = encode_planar_code(build_danzer17_rotation_system())
        proc_trunc = subprocess.run(
            [str(FILTER_FAST), "--max-face", "7", "--mode", "production"],
            input=danzer_pc[:-5],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertNotEqual(proc_trunc.returncode, 0)

        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            p1 = tmp_path / "one.pc"
            p1.write_bytes(danzer_pc)
            p2 = tmp_path / "two_dup.pc"
            p2.write_bytes(danzer_pc + danzer_pc[len(cmp_mod.PC_HEADER):])
            p0 = tmp_path / "empty.pc"
            p0.write_bytes(cmp_mod.PC_HEADER)

            res_dup = cmp_mod.compare_files(p1, p2)
            self.assertFalse(res_dup["exact_match"])
            self.assertEqual(res_dup["cand_duplicates"], 1)

            res_miss = cmp_mod.compare_files(p1, p0)
            self.assertFalse(res_miss["exact_match"])
            self.assertEqual(res_miss["missing_from_cand"], 1)

    def test_verify_lean_ci_negative_control_tightened(self) -> None:
        """Ensure scripts/verify_lean_ci.sh checks the specific type-mismatch diagnostic."""
        ci_script = (ROOT / "scripts" / "verify_lean_ci.sh").read_text(encoding="utf-8")
        self.assertIn('"Type mismatch"', ci_script)
        self.assertIn('"True ↔ Trusted_tammes17_m6_integrated_completeness"', ci_script)


if __name__ == "__main__":
    unittest.main(verbosity=2)
