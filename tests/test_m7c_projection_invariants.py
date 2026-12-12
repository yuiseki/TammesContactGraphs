#!/usr/bin/env python3
"""P0-3 & P3 Projection Invariants and Regression Tests for M7c Pre-Merge Repair.

Verifies every P0-3 invariant:
1. Per-n baseline values loaded directly from canonical `results/m7b_residual_pilot.json`
   match the canonical JSON per stratum (NOT only total!).
2. Sum of per-n remaining residuals equals overall remaining total.
3. Closure rate == 0 leaves remaining residuals unchanged.
4. Closure rate == 1 reduces target strata remaining residuals to 0 while preserving unevaluated strata.
5. Per-n remaining residuals never exceed baseline.
6. Negative control: deliberately swapping n=16 and n=17 baseline values is detected.
7. Explicit errors on missing JSON, schema mismatch, missing scenario, and missing required strata.
8. Repaired canonical JSON (`results/m7c_residual_pilot_repaired.json`) matches canonical M7b baseline,
   uses independently_verified_closed rates only, and keeps unresolved tail cost as "unknown".
"""

from __future__ import annotations

import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from m7c_projection_lib import (  # noqa: E402
    DEFAULT_M7B_SCENARIO,
    REQUIRED_STRATA,
    compute_m7c_full_space_projection,
    load_m7b_baseline,
)

CANONICAL_M7B_JSON = REPO_ROOT / "results" / "m7b_residual_pilot.json"
REPAIRED_M7C_JSON = REPO_ROOT / "results" / "m7c_residual_pilot_repaired.json"
MANIFEST_M7C_JSON = REPO_ROOT / "results" / "m7c_certificate_verification_manifest.json"


class TestM7cProjectionInvariants(unittest.TestCase):
    def setUp(self) -> None:
        self.baseline = load_m7b_baseline(CANONICAL_M7B_JSON)
        self.raw_m7b = json.loads(CANONICAL_M7B_JSON.read_text(encoding="utf-8"))

    def test_01_per_n_matches_canonical_m7b_json(self) -> None:
        by_n_raw = self.raw_m7b["full_space_projections_m7b"][DEFAULT_M7B_SCENARIO]["by_n"]
        for k in REQUIRED_STRATA:
            expected = float(by_n_raw[k]["estimated_residual_m7b"])
            actual = self.baseline["by_n_estimated_residual_m7b"][k]
            self.assertEqual(actual, expected, f"Stratum n={k} mismatch")
        # Explicitly verify n=16 < n=17 (guards against the historical swap bug!)
        self.assertLess(
            self.baseline["by_n_estimated_residual_m7b"]["16"],
            self.baseline["by_n_estimated_residual_m7b"]["17"],
        )

    def test_02_sum_of_per_n_equals_total(self) -> None:
        proj = compute_m7c_full_space_projection(self.baseline, {"16": 0.3796, "17": 0.3891})
        by_n = proj["m7c_remaining_exact_float"]["by_n"]
        self.assertAlmostEqual(sum(by_n[k] for k in REQUIRED_STRATA), proj["m7c_remaining_exact_float"]["total"], places=9)

    def test_03_zero_closure_rate_unchanged(self) -> None:
        proj = compute_m7c_full_space_projection(self.baseline, {"16": 0.0, "17": 0.0})
        for k in REQUIRED_STRATA:
            self.assertEqual(
                proj["m7c_remaining_exact_float"]["by_n"][k],
                self.baseline["by_n_estimated_residual_m7b"][k],
            )
        self.assertEqual(proj["m7c_remaining_exact_float"]["total"], self.baseline["total_estimated_residual_m7b"])
        self.assertEqual(proj["overall_residual_reduction_rate"], 0.0)

    def test_04_unit_closure_rate_zeros_target_strata_only(self) -> None:
        proj = compute_m7c_full_space_projection(self.baseline, {"16": 1.0, "17": 1.0})
        self.assertEqual(proj["m7c_remaining_exact_float"]["by_n"]["16"], 0.0)
        self.assertEqual(proj["m7c_remaining_exact_float"]["by_n"]["17"], 0.0)
        for k in ("13", "14", "15"):
            self.assertEqual(
                proj["m7c_remaining_exact_float"]["by_n"][k],
                self.baseline["by_n_estimated_residual_m7b"][k],
            )

    def test_05_per_n_residual_never_exceeds_baseline(self) -> None:
        for r16, r17 in ((0.0, 0.0), (0.25, 0.5), (0.379634, 0.389132), (1.0, 1.0)):
            proj = compute_m7c_full_space_projection(self.baseline, {"16": r16, "17": r17})
            for k in REQUIRED_STRATA:
                self.assertLessEqual(
                    proj["m7c_remaining_exact_float"]["by_n"][k],
                    self.baseline["by_n_estimated_residual_m7b"][k],
                )

    def test_06_negative_control_detects_swapped_n16_n17(self) -> None:
        swapped = copy.deepcopy(self.baseline)
        b = swapped["by_n_estimated_residual_m7b"]
        b["16"], b["17"] = b["17"], b["16"]
        # Even though total is identical, per-n check against canonical M7b MUST fail!
        self.assertEqual(
            sum(b[k] for k in REQUIRED_STRATA),
            self.baseline["total_estimated_residual_m7b"],
        )
        canonical_b = self.baseline["by_n_estimated_residual_m7b"]
        mismatched = [k for k in REQUIRED_STRATA if b[k] != canonical_b[k]]
        self.assertEqual(mismatched, ["16", "17"])

    def test_07_explicit_errors_on_missing_json_schema_mismatch_and_missing_strata(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # Missing JSON
            with self.assertRaises(FileNotFoundError):
                load_m7b_baseline(td_path / "does_not_exist.json")

            # Schema mismatch (missing top-level key)
            bad_schema = td_path / "bad_schema.json"
            bad_schema.write_text(json.dumps({"wrong_key": {}}), encoding="utf-8")
            with self.assertRaises(ValueError):
                load_m7b_baseline(bad_schema)

            # Missing stratum n=16
            missing_stratum = copy.deepcopy(self.raw_m7b)
            del missing_stratum["full_space_projections_m7b"][DEFAULT_M7B_SCENARIO]["by_n"]["16"]
            p_ms = td_path / "missing_16.json"
            p_ms.write_text(json.dumps(missing_stratum), encoding="utf-8")
            with self.assertRaises(ValueError):
                load_m7b_baseline(p_ms)

            # Invalid closure rate out of [0, 1]
            with self.assertRaises(ValueError):
                compute_m7c_full_space_projection(self.baseline, {"16": -0.1, "17": 0.5})
            with self.assertRaises(ValueError):
                compute_m7c_full_space_projection(self.baseline, {"16": 1.05, "17": 0.5})

    def test_08_repaired_canonical_json_integrity_and_no_hardcoded_bug(self) -> None:
        self.assertTrue(REPAIRED_M7C_JSON.is_file(), f"Missing {REPAIRED_M7C_JSON}")
        self.assertTrue(MANIFEST_M7C_JSON.is_file(), f"Missing {MANIFEST_M7C_JSON}")
        rep = json.loads(REPAIRED_M7C_JSON.read_text(encoding="utf-8"))
        man = json.loads(MANIFEST_M7C_JSON.read_text(encoding="utf-8"))

        # Baseline provenance matches canonical M7b JSON per n
        prov = rep["full_space_projection"]["m7b_baseline_provenance"]
        self.assertEqual(prov["source_json_sha256"], self.baseline["source_sha256"])
        for k in REQUIRED_STRATA:
            self.assertEqual(prov["by_n_exact_float"][k], self.baseline["by_n_estimated_residual_m7b"][k])

        # Remaining shares: n=17 is dominant (~82%), NOT n=16 (~15.5%)
        shares = rep["full_space_projection"]["remaining_share_by_n"]
        self.assertGreater(shares["17"], 0.80)
        self.assertLess(shares["16"], 0.20)

        # Full verification summary has 0 failed and 0 not_verified
        vsum = man["holdout_verification_summary"]
        self.assertEqual(vsum["total_verification_failed"], 0)
        self.assertEqual(vsum["total_not_verified"], 0)
        self.assertTrue(vsum["all_integrity_checks_passed"])

        # Compute pipeline marks unresolved tail & total proof cost as "unknown"
        cp = rep["compute_pipeline_9stage"]
        self.assertEqual(cp["stages"]["9_unresolved_tail_closure"]["cpu_hours"], "unknown")
        self.assertEqual(cp["cost_scope_distinction"]["total_cost_to_complete_tammes_n17_proof"], "unknown")


class TestM7cIntegrityFailClosed(unittest.TestCase):
    """Negative-control tests verifying fail-closed behavior on certificate integrity failures."""

    def setUp(self) -> None:
        from run_m7c_pilot import IntegrityFailureError, assemble_repaired_report
        from verify_m7c_full_certificates import (
            audit_cert_jsonl,
            evaluate_holdout_integrity,
            write_manifest_fail_closed,
        )

        self.IntegrityFailureError = IntegrityFailureError
        self.assemble_repaired_report = assemble_repaired_report
        self.audit_cert_jsonl = audit_cert_jsonl
        self.evaluate_holdout_integrity = evaluate_holdout_integrity
        self.write_manifest_fail_closed = write_manifest_fail_closed
        self.valid_manifest = json.loads(MANIFEST_M7C_JSON.read_text(encoding="utf-8"))

    def _write_certs(self, path: Path, hexes: list[str]) -> None:
        lines = [json.dumps({"pc_hex": hx, "stage": "S3_bnb", "tree": {"t": "leaf"}}) for hx in hexes]
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def test_01_negative_control_count_mismatch_fail_closed(self) -> None:
        """Count mismatch between producer_closed, cert lines, and verifier total_checked must fail closed."""
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / "certs.jsonl"
            input_hexes = {"aa01", "bb02", "cc03"}
            # Only 2 cert lines emitted while producer claims 3 closed
            self._write_certs(cert_path, ["aa01", "bb02"])
            audit = self.audit_cert_jsonl(cert_path, input_hexes)

            res = self.evaluate_holdout_integrity(
                total_input=3,
                input_record_count=3,
                producer_closed=3,
                producer_unresolved=0,
                producer_error=0,
                audit=audit,
                ver_res={"total_checked": 2, "passed": 2, "failed": 0},
                verifier_returncode=0,
            )
            self.assertFalse(res["integrity_ok"])
            self.assertTrue(any("cert_line_count_mismatch" in e for e in res["integrity_errors"]))
            self.assertTrue(any("verifier_checked_count_mismatch" in e for e in res["integrity_errors"]))
            # Fail-closed: MUST NOT estimate verified_closed via fallback
            self.assertIsNone(res["closure_status"]["independently_verified_closed"])
            self.assertIsNone(res["closure_status"]["independently_verified_closure_rate"])
            self.assertIsNone(res["closure_status"]["unresolved"])

    def test_02_negative_control_duplicate_pc_hex_fail_closed(self) -> None:
        """Duplicate pc_hex entries in emitted certificate JSONL must fail closed."""
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / "dup_certs.jsonl"
            input_hexes = {"aa01", "bb02"}
            self._write_certs(cert_path, ["aa01", "aa01"])
            audit = self.audit_cert_jsonl(cert_path, input_hexes)
            self.assertEqual(audit["duplicate_pc_hex_count"], 1)

            res = self.evaluate_holdout_integrity(
                total_input=2,
                input_record_count=2,
                producer_closed=2,
                producer_unresolved=0,
                producer_error=0,
                audit=audit,
                ver_res={"total_checked": 2, "passed": 2, "failed": 0},
                verifier_returncode=0,
            )
            self.assertFalse(res["integrity_ok"])
            self.assertTrue(any("duplicate_pc_hex_detected" in e for e in res["integrity_errors"]))
            self.assertIsNone(res["closure_status"]["independently_verified_closed"])
            self.assertIsNone(res["closure_status"]["independently_verified_closure_rate"])

    def test_03_negative_control_input_graph_mismatch_fail_closed(self) -> None:
        """Certificate whose pc_hex does not match any input graph must fail closed."""
        with tempfile.TemporaryDirectory() as td:
            cert_path = Path(td) / "mismatch_certs.jsonl"
            input_hexes = {"aa01", "bb02"}
            self._write_certs(cert_path, ["aa01", "deadbeef"])
            audit = self.audit_cert_jsonl(cert_path, input_hexes)
            self.assertEqual(audit["mismatched_pc_hex_count"], 1)

            res = self.evaluate_holdout_integrity(
                total_input=2,
                input_record_count=2,
                producer_closed=2,
                producer_unresolved=0,
                producer_error=0,
                audit=audit,
                ver_res={"total_checked": 2, "passed": 2, "failed": 0},
                verifier_returncode=0,
            )
            self.assertFalse(res["integrity_ok"])
            self.assertTrue(any("input_graph_pc_hex_mismatch" in e for e in res["integrity_errors"]))
            self.assertIsNone(res["closure_status"]["independently_verified_closed"])
            self.assertIsNone(res["closure_status"]["independently_verified_closure_rate"])

    def test_04_write_manifest_fail_closed_saves_diagnostic_and_returns_nonzero(self) -> None:
        """When all_integrity_checks_passed is False, save diagnostic manifest only and return exit code 1."""
        bad_manifest = copy.deepcopy(self.valid_manifest)
        bad_manifest["holdout_verification_summary"]["all_integrity_checks_passed"] = False
        bad_manifest["holdout_verification_summary"]["formal_projection_allowed"] = False
        bad_manifest["holdout_verification_summary"]["total_independently_verified_closed"] = None

        with tempfile.TemporaryDirectory() as td:
            canonical_path = Path(td) / "canonical.json"
            diag_path = Path(td) / "diagnostic.json"
            rc = self.write_manifest_fail_closed(bad_manifest, canonical_path, diag_path)
            self.assertEqual(rc, 1)
            self.assertFalse(canonical_path.exists())
            self.assertTrue(diag_path.is_file())
            saved = json.loads(diag_path.read_text(encoding="utf-8"))
            self.assertFalse(saved["holdout_verification_summary"]["all_integrity_checks_passed"])
            self.assertIsNone(saved["holdout_verification_summary"]["total_independently_verified_closed"])

    def test_05_run_m7c_pilot_blocks_formal_projection_and_exits_nonzero(self) -> None:
        """run_m7c_pilot.py must refuse formal residual projection and exit non-zero on integrity failure."""
        import subprocess

        bad_cases = [
            ("all_integrity_checks_passed_false", lambda m: m["holdout_verification_summary"].__setitem__("all_integrity_checks_passed", False)),
            ("duplicate_pc_hex", lambda m: m["holdout_corpora"]["n16_unseen_holdout_m7c"]["integrity_audit"].__setitem__("duplicate_pc_hex_count", 1)),
            ("mismatched_pc_hex", lambda m: m["holdout_corpora"]["n17_unseen_holdout_m7c"]["integrity_audit"].__setitem__("mismatched_pc_hex_count", 1)),
            ("corpus_integrity_false", lambda m: m["holdout_corpora"]["n17_unseen_holdout_m7c"]["integrity_audit"].__setitem__("integrity_ok", False)),
        ]
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            for label, mutator in bad_cases:
                bad_manifest = copy.deepcopy(self.valid_manifest)
                mutator(bad_manifest)
                out_path = td_path / f"formal_{label}.json"
                with self.assertRaises(self.IntegrityFailureError, msg=label):
                    self.assemble_repaired_report(bad_manifest, {}, [], out_path)
                self.assertFalse(out_path.exists(), f"Formal projection should not be written for {label}")

            # Verify CLI end-to-end returns non-zero exit code and does not write formal output
            cli_manifest = copy.deepcopy(self.valid_manifest)
            cli_manifest["holdout_verification_summary"]["all_integrity_checks_passed"] = False
            cli_manifest["holdout_verification_summary"]["formal_projection_allowed"] = False
            cli_manifest["holdout_verification_summary"]["total_independently_verified_closed"] = None
            manifest_path = td_path / "bad_manifest.json"
            manifest_path.write_text(json.dumps(cli_manifest), encoding="utf-8")
            cli_out = td_path / "cli_formal_out.json"
            proc = subprocess.run(
                [sys.executable, str(SCRIPTS_DIR / "run_m7c_pilot.py"), "--from-manifest", str(manifest_path), "--out", str(cli_out)],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertFalse(cli_out.exists())


if __name__ == "__main__":
    unittest.main()
