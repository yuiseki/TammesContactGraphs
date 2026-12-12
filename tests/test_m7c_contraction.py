#!/usr/bin/env python3
"""M7c Contraction-Based Certified Closure & Adversarial Tamper-Rejection Test Suite.

Pre-merge repair (P2-1, P2-2, P2-3, P2-4):
- Zero silent passes: missing binaries or fixtures FAIL immediately (no `if is_file():` skips).
- Clean-checkout CI round-trip (`fixture -> producer -> m2-v4.0 cert -> MPFR/GMP verifier -> assertions`)
  across small deterministic formal fixtures covering:
  1. Gram root refutation without branching (`gram_root_n16`, `gram_root_n17`)
  2. Gram contraction node (`G`) genuinely required (`gram_node_n17`), plus regression test
     for the `contract_gram()` unrecorded-contraction bug (stripping `G` MUST fail MPFR verification).
  3. LP-OBBT contraction node (`B`) (`lp_obbt_n17`).
  4. Krawczyk contraction (`K`) genuinely required (`krawczyk_required_n16`, closes under M7c_full,
     does NOT close under `--no-krawczyk --no-mv-ineq` at 8,192 nodes).
  5. Feasible positive control (`danzer_34_feasible_positive_control` + all 40 convex E2 Danzer
     spanning subgraphs producing 0/40 false refutations without `--danzer-ball`).
  6. Danzer boundary solution (`tests/fixtures/danzer_34_ball_cert.jsonl`, 1/1 MPFR PASS under
     `S3_danzer_ball_tree` and rejected with `"danzer_ball_not_allowed"` when stage tampered).
- Strengthened adversarial negative controls (P2-4): start from genuine MPFR-accepted certificates,
  mutate ONE field/node while preserving identical compact JSON serialization (`separators=(",", ":")`),
  and assert rejection with the intended structured mathematical/schema reason.
"""

from __future__ import annotations

import copy
import json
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
REGRESSION_FIXTURES_JSON = REPO_ROOT / "tests" / "fixtures" / "m7c_regression_fixtures.json"

PC_HEADER = b">>planar_code<<"


def _collect_node_types(node: dict, out: set[str]) -> None:
    t = node.get("t")
    if isinstance(t, str):
        out.add(t)
    for k in ("l", "r", "c"):
        ch = node.get(k)
        if isinstance(ch, dict):
            _collect_node_types(ch, out)


def _strip_first_node_of_type(node: dict, target_t: str) -> tuple[dict, bool]:
    if node.get("t") == target_t and isinstance(node.get("c"), dict):
        return copy.deepcopy(node["c"]), True
    out = copy.deepcopy(node)
    for k in ("l", "r", "c"):
        if isinstance(out.get(k), dict):
            new_ch, hit = _strip_first_node_of_type(out[k], target_t)
            out[k] = new_ch
            if hit:
                return out, True
    return out, False


def _mutate_first_node_of_type(node: dict, target_t: str, mutator) -> tuple[dict, bool]:
    out = copy.deepcopy(node)
    if out.get("t") == target_t:
        mutator(out)
        return out, True
    for k in ("l", "r", "c"):
        if isinstance(out.get(k), dict):
            new_ch, hit = _mutate_first_node_of_type(out[k], target_t, mutator)
            out[k] = new_ch
            if hit:
                return out, True
    return out, False


def _run_verifier_jsonl(cert_obj: dict | str) -> tuple[int, dict]:
    text = cert_obj if isinstance(cert_obj, str) else json.dumps(cert_obj, separators=(",", ":"))
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "cert.jsonl"
        p.write_text(text + "\n", encoding="utf-8")
        proc = subprocess.run([str(VERIFIER_BIN), str(p)], capture_output=True)
        out = json.loads(proc.stdout.decode("utf-8"))
        return proc.returncode, out


def _generate_cert_for_pc_hex(pc_hex: str, extra_args: list[str] | None = None) -> tuple[dict, str | None]:
    pc_bytes = PC_HEADER + bytes.fromhex(pc_hex)
    args = [
        str(SOLVER_BIN),
        "--poly-flags", "511",
        "--max-bnb-nodes", "8192",
        "--max-depth", "26",
        "--max-graph-ms", "5000",
    ]
    if extra_args:
        args.extend(extra_args)
    with tempfile.TemporaryDirectory() as td:
        cert_path = Path(td) / "out.jsonl"
        args += ["--certs-out", str(cert_path)]
        proc = subprocess.run(args, input=pc_bytes, capture_output=True, check=True)
        sres = json.loads(proc.stdout.decode("utf-8"))
        cert_text = cert_path.read_text(encoding="utf-8").strip() if cert_path.is_file() else ""
        return sres, (cert_text if cert_text else None)


class TestM7cContraction(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not SOLVER_BIN.is_file():
            raise AssertionError(f"Missing required binary: {SOLVER_BIN}")
        if not VERIFIER_BIN.is_file():
            raise AssertionError(f"Missing required binary: {VERIFIER_BIN}")
        if not REGRESSION_FIXTURES_JSON.is_file():
            raise AssertionError(f"Missing required fixture file: {REGRESSION_FIXTURES_JSON}")
        cls.fixture_doc = json.loads(REGRESSION_FIXTURES_JSON.read_text(encoding="utf-8"))
        cls.fixtures_by_id = {f["id"]: f for f in cls.fixture_doc["fixtures"]}

    def test_01_danzer_40_positive_control_zero_false_refutations(self) -> None:
        self.assertTrue(DANZER_36_PC.is_file(), f"Missing {DANZER_36_PC}")
        proc = subprocess.run(
            [
                str(SOLVER_BIN),
                "--poly-flags", "511",
                "--max-bnb-nodes", "2048",
                "--max-depth", "24",
                "--max-graph-ms", "100",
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

        # Verify target node types present in Danzer boundary cert
        cert_obj = json.loads(DANZER_34_FIXTURE.read_text(encoding="utf-8").strip())
        nodes: set[str] = set()
        _collect_node_types(cert_obj["tree"], nodes)
        for req in self.fixture_doc["danzer_boundary_fixture"]["required_node_types"]:
            self.assertIn(req, nodes)

        # Tamper stage to S3_tree_3d_ia preserving exact compact serialization -> MUST fail with danzer_ball_not_allowed
        tampered_obj = copy.deepcopy(cert_obj)
        tampered_obj["stage"] = "S3_tree_3d_ia"
        rc, out = _run_verifier_jsonl(tampered_obj)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failed"], 1)
        self.assertEqual(out["failures"][0]["reason"], "danzer_ball_not_allowed")

    def test_03_ci_roundtrip_formal_fixtures_all_contraction_nodes(self) -> None:
        """Clean-checkout CI round-trip: fixture -> producer -> m2-v4.0 cert -> MPFR verifier -> assertions."""
        for fid in ("gram_root_n16", "gram_root_n17", "gram_node_n17", "lp_obbt_n17", "krawczyk_required_n16"):
            fx = self.fixtures_by_id[fid]
            with self.subTest(fixture=fid):
                sres, cert_text = _generate_cert_for_pc_hex(fx["pc_hex"])
                self.assertEqual(sres["total_input"], 1)
                self.assertEqual(sres["certified_closed"], 1, f"{fid} must close (0-closed silent pass forbidden)")
                self.assertEqual(sres["error"], 0)
                self.assertIsNotNone(cert_text)

                cert_obj = json.loads(cert_text)
                self.assertEqual(cert_obj["pc_hex"], fx["pc_hex"])
                self.assertEqual(cert_obj["ver"], "m2-v4.0")

                nodes: set[str] = set()
                _collect_node_types(cert_obj["tree"], nodes)
                for req in fx.get("required_node_types", []):
                    self.assertIn(req, nodes, f"{fid} proof tree missing required node type {req!r} (got {sorted(nodes)})")
                for forb in fx.get("forbidden_node_types", []):
                    self.assertNotIn(forb, nodes, f"{fid} proof tree should not branch with {forb!r}")
                if "expected_exact_tree" in fx:
                    self.assertEqual(cert_obj["tree"], fx["expected_exact_tree"])

                rc, vres = _run_verifier_jsonl(cert_text)
                self.assertEqual(rc, 0, f"{fid} MPFR verification failed: {vres}")
                self.assertEqual(vres["total_checked"], 1)
                self.assertEqual(vres["passed"], 1)
                self.assertEqual(vres["failed"], 0)

        # Prove krawczyk_required_n16 genuinely requires Krawczyk at 8,192 nodes
        k_fx = self.fixtures_by_id["krawczyk_required_n16"]
        sres_no_k, _ = _generate_cert_for_pc_hex(k_fx["pc_hex"], extra_args=["--no-krawczyk", "--no-mv-ineq"])
        self.assertEqual(sres_no_k["certified_closed"], 0, "krawczyk_required_n16 should not close without Krawczyk")

        # Feasible positive control single graph
        pos_fx = self.fixtures_by_id["danzer_34_feasible_positive_control"]
        sres_pos, _ = _generate_cert_for_pc_hex(pos_fx["pc_hex"])
        self.assertEqual(sres_pos["certified_closed"], 0)

    def test_04_adversarial_tamper_rejection_from_genuine_accepted_certs(self) -> None:
        """P2-4: Accept genuine cert -> mutate 1 field/node with identical compact JSON -> verify intended rejection."""
        # A. Genuine LP-OBBT cert (lp_obbt_n17)
        sres_b, cert_b_text = _generate_cert_for_pc_hex(self.fixtures_by_id["lp_obbt_n17"]["pc_hex"])
        self.assertEqual(sres_b["certified_closed"], 1)
        cert_b = json.loads(cert_b_text)
        rc, v_ok = _run_verifier_jsonl(cert_b)
        self.assertEqual(rc, 0)
        self.assertEqual(v_ok["passed"], 1)

        # A1. Tamper LP-OBBT dual vector y -> []
        t_obbt_y = copy.deepcopy(cert_b)
        t_obbt_y["tree"], hit = _mutate_first_node_of_type(t_obbt_y["tree"], "B", lambda n: n.__setitem__("y", []))
        self.assertTrue(hit)
        rc, out = _run_verifier_jsonl(t_obbt_y)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "obbt_farkas_failed")

        # A2. Tamper LP-OBBT bound b (make impossible tight bound) -> obbt_farkas_failed
        t_obbt_b = copy.deepcopy(cert_b)
        def _tamper_b(n: dict) -> None:
            n["b"] = 3.14 if n.get("d") == 0 else 0.01
        t_obbt_b["tree"], hit = _mutate_first_node_of_type(t_obbt_b["tree"], "B", _tamper_b)
        self.assertTrue(hit)
        rc, out = _run_verifier_jsonl(t_obbt_b)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "obbt_farkas_failed")

        # A3. Tamper LP-OBBT direction d -> 2 -> obbt_invalid_params
        t_obbt_d = copy.deepcopy(cert_b)
        t_obbt_d["tree"], hit = _mutate_first_node_of_type(t_obbt_d["tree"], "B", lambda n: n.__setitem__("d", 2))
        self.assertTrue(hit)
        rc, out = _run_verifier_jsonl(t_obbt_d)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "obbt_invalid_params")

        # A4. Tamper LP-OBBT bound b -> NaN while preserving compact JSON serialization (no spaces!)
        t_obbt_nan_obj = copy.deepcopy(cert_b)
        t_obbt_nan_obj["tree"], hit = _mutate_first_node_of_type(t_obbt_nan_obj["tree"], "B", lambda n: n.__setitem__("b", 123456.789))
        self.assertTrue(hit)
        compact_nan = json.dumps(t_obbt_nan_obj, separators=(",", ":")).replace('"b":123456.789', '"b":NaN', 1)
        rc, out = _run_verifier_jsonl(compact_nan)
        self.assertNotEqual(rc, 0)
        self.assertIn(out["failures"][0]["reason"], ("obbt_invalid_params", "tree_parse_error"))

        # B. Regression test for contract_gram() unrecorded-contraction bug:
        # Take genuine gram_node_n17 cert (passes 1/1), strip "G" wrapper -> MUST be rejected!
        sres_g, cert_g_text = _generate_cert_for_pc_hex(self.fixtures_by_id["gram_node_n17"]["pc_hex"])
        self.assertEqual(sres_g["certified_closed"], 1)
        cert_g = json.loads(cert_g_text)
        rc, v_ok = _run_verifier_jsonl(cert_g)
        self.assertEqual(rc, 0)
        self.assertEqual(v_ok["passed"], 1)

        t_strip_g = copy.deepcopy(cert_g)
        t_strip_g["tree"], hit = _strip_first_node_of_type(t_strip_g["tree"], "G")
        self.assertTrue(hit)
        rc, out = _run_verifier_jsonl(t_strip_g)
        self.assertNotEqual(rc, 0, "Stripping G node (unrecorded Gram contraction) MUST be rejected")
        self.assertEqual(out["failures"][0]["reason"], "contract_empty_gram_not_empty")

        # C. Genuine cert u-interval narrowing -> u_enclosure_failed
        t_u = copy.deepcopy(cert_g)
        t_u["u"] = [0.61, 0.62]
        rc, out = _run_verifier_jsonl(t_u)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "u_enclosure_failed")

        # D. Genuine Krawczyk cert with dropped right branch on split node -> split_*_invalid
        sres_k, cert_k_text = _generate_cert_for_pc_hex(self.fixtures_by_id["krawczyk_required_n16"]["pc_hex"])
        self.assertEqual(sres_k["certified_closed"], 1)
        cert_k = json.loads(cert_k_text)
        rc, v_ok = _run_verifier_jsonl(cert_k)
        self.assertEqual(rc, 0)
        t_drop_r = copy.deepcopy(cert_k)
        t_drop_r["tree"], hit = _mutate_first_node_of_type(t_drop_r["tree"], "A", lambda n: n.pop("r", None))
        self.assertTrue(hit)
        rc, out = _run_verifier_jsonl(t_drop_r)
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "split_ang_invalid")

        # E. Forged contraction leaves on feasible Danzer 34-edge graph -> rejected for exact mathematical reasons
        danzer_hex = self.fixtures_by_id["danzer_34_feasible_positive_control"]["pc_hex"]
        base_danzer = {
            "ver": "m2-v4.0",
            "stage": "S3_tree_3d_ia",
            "poly_flags": 511,
            "feedback": 1,
            "mv_ineq": 1,
            "krawczyk": 1,
            "u": [0.599999999999, 0.628094415072],
            "seed": [6, 14],
            "pc_hex": danzer_hex,
        }
        rc, out = _run_verifier_jsonl(dict(base_danzer, tree={"t": "E", "k": "gram"}))
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "contract_empty_gram_not_empty")

        rc, out = _run_verifier_jsonl(dict(base_danzer, tree={"t": "E", "k": "krawczyk"}))
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "contract_empty_krawczyk_not_empty")

        rc, out = _run_verifier_jsonl(dict(base_danzer, tree={"t": "G", "c": {"t": "K", "c": {"t": "L"}}}))
        self.assertNotEqual(rc, 0)
        self.assertEqual(out["failures"][0]["reason"], "leaf_not_refuted")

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
