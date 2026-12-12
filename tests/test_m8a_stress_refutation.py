#!/usr/bin/env python3
"""
M8a Track D — Positive Controls, Adversarial Negative Controls, Fail-Closed
Certificate Integrity Controls, and m2-v4.0 Backward Compatibility Tests.
"""

from __future__ import annotations

import copy
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOLVER_BIN = ROOT / "build" / "m8a_stress_solver"
VERIFIER_BIN = ROOT / "build" / "verify_m2_strict_mpfr"
FIXTURE_PATH = ROOT / "tests" / "fixtures" / "m8a_regression_fixtures.json"

sys.path.insert(0, str(ROOT / "scripts"))
from verify_m8a_full_certificates import (  # noqa: E402
    PLANAR_CODE_HEADER,
    verify_certificate_file,
    write_planar_code_graphs,
)


def encode_planar_code(adj_1based: list[list[int]]) -> bytes:
    """Encode a 1-based cyclic neighbor list into a single planar_code graph record."""
    out = bytearray([len(adj_1based)])
    for nbrs in adj_1based:
        out.extend(nbrs)
        out.append(0)
    return bytes(out)


def run_solver_bytes(
    graphs: list[bytes],
    stress_mode: str = "dynamic",
    max_graph_ms: int = 250,
    max_bnb_nodes: int = 4096,
    u_lo: float | None = None,
    u_hi: float | None = None,
) -> tuple[dict, str]:
    with tempfile.TemporaryDirectory() as td:
        td_path = pathlib.Path(td)
        pc_path = td_path / "in.pc"
        certs_path = td_path / "certs.jsonl"
        write_planar_code_graphs(pc_path, graphs)
        cmd = [
            str(SOLVER_BIN),
            "--stress-mode",
            stress_mode,
            "--max-graph-ms",
            str(max_graph_ms),
            "--max-bnb-nodes",
            str(max_bnb_nodes),
            "--certs-out",
            str(certs_path),
        ]
        if u_lo is not None:
            cmd += ["--u-lo", str(u_lo)]
        if u_hi is not None:
            cmd += ["--u-hi", str(u_hi)]
        with pc_path.open("rb") as fin:
            proc = subprocess.run(cmd, stdin=fin, capture_output=True, text=True, check=True)
        certs_text = certs_path.read_text(encoding="utf-8") if certs_path.is_file() else ""
        return json.loads(proc.stdout), certs_text


def run_verifier_lines(lines: list[str], allow_custom_u: bool = False) -> dict:
    with tempfile.TemporaryDirectory() as td:
        cert_path = pathlib.Path(td) / "test.jsonl"
        cert_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        cmd = [str(VERIFIER_BIN), str(cert_path)]
        if allow_custom_u:
            cmd.append("--allow-custom-u")
        proc = subprocess.run(cmd, capture_output=True, text=True)
        return json.loads(proc.stdout)


class TestM8aPositiveControls(unittest.TestCase):
    """Realizable equilibrium-stressable configurations MUST NEVER be refuted."""

    @classmethod
    def setUpClass(cls) -> None:
        if not SOLVER_BIN.is_file():
            raise RuntimeError(f"Missing solver binary: {SOLVER_BIN}")
        if not VERIFIER_BIN.is_file():
            raise RuntimeError(f"Missing verifier binary: {VERIFIER_BIN}")

    def test_danzer17_e34_never_refuted(self) -> None:
        pc = ROOT / "build" / "danzer17.pc"
        if not pc.is_file():
            self.skipTest("build/danzer17.pc not present")
        with tempfile.TemporaryDirectory() as td:
            certs = pathlib.Path(td) / "c.jsonl"
            with pc.open("rb") as fin:
                proc = subprocess.run(
                    [
                        str(SOLVER_BIN),
                        "--stress-mode",
                        "dynamic",
                        "--max-graph-ms",
                        "250",
                        "--max-bnb-nodes",
                        "4096",
                        "--certs-out",
                        str(certs),
                    ],
                    stdin=fin,
                    capture_output=True,
                    text=True,
                    check=True,
                )
            res = json.loads(proc.stdout)
            self.assertEqual(res["total_input"], 1)
            self.assertEqual(res["certified_closed"], 0, f"Danzer 17 falsely refuted: {res}")

    def test_danzer_40_convex_never_refuted(self) -> None:
        pc = ROOT / "build" / "danzer_40_convex.pc"
        if not pc.is_file():
            self.skipTest("build/danzer_40_convex.pc not present")
        with tempfile.TemporaryDirectory() as td:
            certs = pathlib.Path(td) / "c.jsonl"
            with pc.open("rb") as fin:
                proc = subprocess.run(
                    [
                        str(SOLVER_BIN),
                        "--stress-mode",
                        "dynamic",
                        "--max-graph-ms",
                        "150",
                        "--max-bnb-nodes",
                        "4096",
                        "--certs-out",
                        str(certs),
                    ],
                    stdin=fin,
                    capture_output=True,
                    text=True,
                    check=True,
                )
            res = json.loads(proc.stdout)
            self.assertEqual(res["total_input"], 40)
            self.assertEqual(res["certified_closed"], 0, f"Danzer 40 convex falsely refuted: {res}")

    def test_platonic_octahedron_never_refuted(self) -> None:
        # Regular octahedron (n=6, E=12, 8 triangles, u = 0)
        # 1:(0,0,1), 2:(1,0,0), 3:(0,1,0), 4:(-1,0,0), 5:(0,-1,0), 6:(0,0,-1)
        octa = encode_planar_code([
            [2, 3, 4, 5],
            [1, 5, 6, 3],
            [1, 2, 6, 4],
            [1, 3, 6, 5],
            [1, 4, 6, 2],
            [2, 5, 4, 3],
        ])
        res, _ = run_solver_bytes([octa], stress_mode="dynamic", u_lo=-0.02, u_hi=0.02)
        self.assertEqual(res["total_input"], 1)
        self.assertEqual(res["certified_closed"], 0, f"Octahedron falsely refuted: {res}")

    def test_platonic_icosahedron_never_refuted(self) -> None:
        # Regular icosahedron (n=12, E=30, 20 triangles, u = 1/sqrt(5) ~= 0.4472136)
        ico = encode_planar_code([
            [2, 3, 4, 5, 6],
            [1, 6, 11, 7, 3],
            [1, 2, 7, 8, 4],
            [1, 3, 8, 9, 5],
            [1, 4, 9, 10, 6],
            [1, 5, 10, 11, 2],
            [2, 11, 12, 8, 3],
            [3, 7, 12, 9, 4],
            [4, 8, 12, 10, 5],
            [5, 9, 12, 11, 6],
            [6, 10, 12, 7, 2],
            [7, 11, 10, 9, 8],
        ])
        res, _ = run_solver_bytes([ico], stress_mode="dynamic", u_lo=0.44, u_hi=0.455)
        self.assertEqual(res["total_input"], 1)
        self.assertEqual(res["certified_closed"], 0, f"Icosahedron falsely refuted: {res}")

    def test_zero_stress_edge_square_pyramid_never_refuted(self) -> None:
        # Square pyramid (n=5, E=8, 4 triangles + 1 square, exact realization at u=0):
        # 1:(0,0,1), 2:(1,0,0), 3:(0,1,0), 4:(-1,0,0), 5:(0,-1,0).
        # ALL 4 pole edges (1,2),(1,3),(1,4),(1,5) are mathematically forced to carry
        # ZERO equilibrium stress (w=0), while the 4 equatorial edges carry w=1/4.
        # Soundness rule: zero-stress edges are allowed, so this MUST NOT be refuted!
        sq_pyr = encode_planar_code([
            [2, 3, 4, 5],
            [1, 5, 3],
            [1, 2, 4],
            [1, 3, 5],
            [1, 4, 2],
        ])
        res, _ = run_solver_bytes([sq_pyr], stress_mode="dynamic", u_lo=-0.02, u_hi=0.02)
        self.assertEqual(res["total_input"], 1)
        self.assertEqual(res["certified_closed"], 0, f"Zero-stress-edge square pyramid falsely refuted: {res}")


class TestM8aRegressionAndAdversarialNegatives(unittest.TestCase):
    """Fixture verification, m2-v4.0 backward compatibility, and 10 adversarial mutations."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.fixtures = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_genuine_m8a_and_legacy_v4_fixtures_pass_100pct(self) -> None:
        lines = [json.dumps(c, separators=(",", ":")) for c in self.fixtures["valid_certs"]]
        v = run_verifier_lines(lines)
        self.assertEqual(v["total_checked"], len(lines))
        self.assertEqual(v["passed"], len(lines), f"Valid fixture failed: {v}")
        self.assertEqual(v["failed"], 0)
        self.assertEqual(v["verifier_version"], "m2-strict-mpfr-v5.0")

    def _find_s4_cert(self) -> dict:
        for c in self.fixtures["valid_certs"]:
            if c.get("stage") == "S4_optimality_stress_infeasible":
                return copy.deepcopy(c)
        raise AssertionError("No S4_optimality_stress_infeasible cert in fixtures")

    def _find_tree_opt_cert(self) -> dict:
        for c in self.fixtures["valid_certs"]:
            if c.get("stage") == "S3_optimality_tree_3d_ia":
                return copy.deepcopy(c)
        raise AssertionError("No S3_optimality_tree_3d_ia cert in fixtures")

    def _find_first_stress_leaf_y(self, node: dict) -> list:
        if node.get("t") == "S":
            return node["y"]
        for k in ("c", "l", "r"):
            if k in node and isinstance(node[k], dict):
                res = self._find_first_stress_leaf_y(node[k])
                if res is not None:
                    return res
        return None

    def test_neg1_negative_dual_weight_rejected(self) -> None:
        cert = self._find_s4_cert()
        y = self._find_first_stress_leaf_y(cert["tree"])
        y[0][1] = -abs(y[0][1])
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg2_empty_dual_vector_rejected(self) -> None:
        cert = self._find_s4_cert()
        y = self._find_first_stress_leaf_y(cert["tree"])
        y.clear()
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg3_out_of_range_row_rejected(self) -> None:
        cert = self._find_s4_cert()
        y = self._find_first_stress_leaf_y(cert["tree"])
        y[0][0] = 2 * cert["n"] * cert["n"] + 5
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg4_diagonal_row_i_eq_k_rejected(self) -> None:
        cert = self._find_s4_cert()
        y = self._find_first_stress_leaf_y(cert["tree"])
        y[0][0] = 0  # pair=0 => i=0, k=0
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg5_perturbed_dual_breaking_farkas_rejected(self) -> None:
        cert = self._find_s4_cert()
        y = self._find_first_stress_leaf_y(cert["tree"])
        # Keep only a single dual row, which cannot strictly dominate all E edges
        del y[1:]
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg6_refutation_kind_geom_on_s4_rejected(self) -> None:
        cert = self._find_s4_cert()
        cert["refutation_kind"] = "geometrically_infeasible"
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)
        self.assertEqual(v["failures"][0]["reason"], "refutation_kind_mismatch")

    def test_neg7_refutation_kind_opt_on_s3_tree_rejected(self) -> None:
        for c in self.fixtures["valid_certs"]:
            if c.get("stage") == "S3_tree_3d_ia":
                cert = copy.deepcopy(c)
                cert["refutation_kind"] = "optimality_infeasible"
                v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
                self.assertEqual(v["passed"], 0)
                self.assertEqual(v["failed"], 1)
                self.assertEqual(v["failures"][0]["reason"], "refutation_kind_mismatch")
                return
        self.fail("No S3_tree_3d_ia cert in fixtures")

    def test_neg8_narrowed_u_interval_rejected(self) -> None:
        cert = self._find_s4_cert()
        cert["u"] = [0.625, 0.626]
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)
        self.assertEqual(v["failures"][0]["reason"], "u_enclosure_failed")

    def test_neg9_corrupted_pc_hex_rejected(self) -> None:
        cert = self._find_s4_cert()
        cert["pc_hex"] = "ff" + cert["pc_hex"][2:]
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)

    def test_neg10_stress_leaf_smuggled_into_geom_tree_rejected(self) -> None:
        cert = self._find_tree_opt_cert()
        cert["stage"] = "S3_tree_3d_ia"
        cert["refutation_kind"] = "geometrically_infeasible"
        v = run_verifier_lines([json.dumps(cert, separators=(",", ":"))])
        self.assertEqual(v["passed"], 0)
        self.assertEqual(v["failed"], 1)


class TestM8aFailClosedIntegrity(unittest.TestCase):
    """verify_m8a_full_certificates.py MUST fail-closed on duplicate idx / mismatch / OOR."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.fixtures = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))
        cls.valid_s4 = next(
            c for c in cls.fixtures["valid_certs"]
            if c.get("stage") == "S4_optimality_stress_infeasible"
        )

    def test_fail_closed_on_duplicate_idx(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            pc = td_p / "corpus.pc"
            certs = td_p / "certs.jsonl"
            g_bytes = bytes.fromhex(self.valid_s4["pc_hex"])
            write_planar_code_graphs(pc, [g_bytes])
            c0 = copy.deepcopy(self.valid_s4)
            c0["idx"] = 0
            certs.write_text(
                json.dumps(c0, separators=(",", ":")) + "\n"
                + json.dumps(c0, separators=(",", ":")) + "\n",
                encoding="utf-8",
            )
            res = verify_certificate_file(pc, certs, VERIFIER_BIN)
            self.assertFalse(res["integrity_ok"])
            self.assertIsNone(res["verified_closed"])

    def test_fail_closed_on_pc_hex_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            pc = td_p / "corpus.pc"
            certs = td_p / "certs.jsonl"
            # Put a different graph in corpus index 0
            other = next(
                c for c in self.fixtures["valid_certs"]
                if c["pc_hex"] != self.valid_s4["pc_hex"]
            )
            write_planar_code_graphs(pc, [bytes.fromhex(other["pc_hex"])])
            c0 = copy.deepcopy(self.valid_s4)
            c0["idx"] = 0
            certs.write_text(json.dumps(c0, separators=(",", ":")) + "\n", encoding="utf-8")
            res = verify_certificate_file(pc, certs, VERIFIER_BIN)
            self.assertFalse(res["integrity_ok"])
            self.assertIsNone(res["verified_closed"])


if __name__ == "__main__":
    unittest.main()
