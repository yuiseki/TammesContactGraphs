"""Unit and integration tests for platform-independent Stage 0 CPU accounting."""

from __future__ import annotations

import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import stage0_ledger  # noqa: E402


def _make_run(
    run_id: str,
    cpu_seconds: float,
    *,
    platform: str = "macos",
    budget_category: str = "local_stage0",
    exit_code: int = 0,
    measurement_status: str = "measured",
) -> dict:
    return {
        "run_id": run_id,
        "record_kind": "run",
        "budget_category": budget_category,
        "platform": platform,
        "measurement_method": "python_rusage_children",
        "measurement_status": measurement_status,
        "timestamp_utc": "2026-12-11T00:00:00Z",
        "mission": "test",
        "step": "unit-test",
        "command": ["python3", "-c", "pass"],
        "exit_code": exit_code,
        "wall_seconds": cpu_seconds,
        "cpu_seconds": cpu_seconds,
        "user_seconds": cpu_seconds,
        "sys_seconds": 0.0,
        "max_rss_bytes": 1024 * 1024,
        "git_ref": "test",
        "superseded_by": None,
        "source": "tests/test_stage0_accounting.py",
        "notes": "",
    }


def _make_snapshot(
    run_id: str,
    cpu_seconds: float,
    *,
    platform: str = "linux",
    superseded_by: str | None = None,
    includes_baseline: float | None = 907.12,
) -> dict:
    return {
        "run_id": run_id,
        "record_kind": "cumulative_snapshot",
        "budget_category": "local_stage0",
        "platform": platform,
        "measurement_method": "systemd_cgroup_v2",
        "measurement_status": "mixed_measured_and_estimated",
        "timestamp_utc": "2026-12-08T07:05:26Z",
        "mission": "M1-M5",
        "step": "snapshot",
        "command": None,
        "exit_code": 0,
        "wall_seconds": None,
        "cpu_seconds": cpu_seconds,
        "user_seconds": None,
        "sys_seconds": None,
        "max_rss_bytes": None,
        "git_ref": "a0a369f",
        "superseded_by": superseded_by,
        "includes_baseline_cpu_seconds": includes_baseline,
        "source": "synthetic",
        "notes": "",
    }


def _make_gap(
    run_id: str,
    *,
    platform: str = "macos",
    budget_category: str = "local_stage0",
) -> dict:
    return {
        "run_id": run_id,
        "record_kind": "unmeasured_gap",
        "budget_category": budget_category,
        "platform": platform,
        "measurement_method": "unmeasured",
        "measurement_status": "unmeasured",
        "timestamp_utc": "2026-12-10T05:14:09Z",
        "mission": "M5",
        "step": "gap",
        "command": None,
        "exit_code": None,
        "wall_seconds": None,
        "cpu_seconds": None,
        "user_seconds": None,
        "sys_seconds": None,
        "max_rss_bytes": None,
        "git_ref": "e9fd31e",
        "superseded_by": None,
        "source": "synthetic",
        "notes": "Synthetic unmeasured gap",
    }


class TestStage0Accounting(unittest.TestCase):
    def test_1_superseded_linux_snapshots_no_double_counting(self):
        ledger = stage0_ledger.create_empty_ledger()
        ledger["records"] = [
            _make_snapshot(
                "linux-snap-old",
                4589.347602,
                superseded_by="linux-snap-new",
            ),
            _make_snapshot(
                "linux-snap-new",
                5092.570875,
                superseded_by=None,
            ),
        ]
        summary = stage0_ledger.summarize_ledger(ledger)
        local = summary["local_stage0"]
        self.assertAlmostEqual(local["confirmed_cpu_seconds"], 5092.570875, places=6)
        self.assertAlmostEqual(
            local["by_platform"]["linux"]["confirmed_cpu_seconds"],
            5092.570875,
            places=6,
        )
        self.assertEqual(len(local["superseded_snapshots"]), 1)
        self.assertEqual(local["superseded_snapshots"][0]["run_id"], "linux-snap-old")
        self.assertTrue(local["remaining_budget_certain"])

    def test_2_duplicate_run_id_rejected(self):
        ledger = stage0_ledger.create_empty_ledger()
        ledger["records"] = [
            _make_run("dup-1", 10.0),
            _make_run("dup-1", 20.0),
        ]
        errors = stage0_ledger.validate_ledger(ledger)
        self.assertTrue(any("duplicated" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "ledger.json"
            good = stage0_ledger.create_empty_ledger()
            good["records"] = [_make_run("dup-1", 10.0)]
            stage0_ledger.save_ledger_atomic(p, good)
            with self.assertRaises(stage0_ledger.LedgerValidationError):
                stage0_ledger.append_record(p, _make_run("dup-1", 5.0))

    def test_3_failed_builds_included_in_totals(self):
        ledger = stage0_ledger.create_empty_ledger()
        ledger["records"] = [
            _make_run("ok-1", 12.5, exit_code=0),
            _make_run("fail-1", 31.6, exit_code=1),
            _make_run("fail-2", 4.9, exit_code=2),
        ]
        summary = stage0_ledger.summarize_ledger(ledger)
        local = summary["local_stage0"]
        self.assertAlmostEqual(local["confirmed_cpu_seconds"], 49.0, places=6)
        self.assertEqual(local["failed_runs"], 2)
        self.assertAlmostEqual(local["failed_runs_cpu_seconds"], 36.5, places=6)

    def test_4_github_actions_ci_separated_from_local_stage0_budget(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "ledger.json"
            ledger = stage0_ledger.create_empty_ledger()
            ledger["records"] = [
                _make_run("local-1", 3600.0, platform="macos", budget_category="local_stage0"),
                _make_run(
                    "gha-1",
                    50000.0,
                    platform="github_actions",
                    budget_category="github_actions_ci",
                ),
                _make_gap(
                    "gha-gap-1",
                    platform="github_actions",
                    budget_category="github_actions_ci",
                ),
            ]
            stage0_ledger.save_ledger_atomic(p, ledger)
            summary = stage0_ledger.summarize_ledger(ledger)
            self.assertAlmostEqual(
                summary["local_stage0"]["confirmed_cpu_seconds"], 3600.0, places=6
            )
            self.assertAlmostEqual(
                summary["github_actions_ci"]["confirmed_cpu_seconds"], 50000.0, places=6
            )
            self.assertEqual(len(summary["github_actions_ci"]["unmeasured_gaps"]), 1)
            # GHA spend & GHA unmeasured gap must NOT block local Stage 0 M6 preflight
            code, res = stage0_ledger.evaluate_preflight(p, mission="M6", required_cpu_hours=5.0)
            self.assertEqual(code, stage0_ledger.EXIT_APPROVED)
            self.assertTrue(res["approved"])

    def test_5_unmeasured_local_gaps_never_zero_and_block_m6_preflight(self):
        # An unmeasured_gap with cpu_seconds=0 must be rejected by schema validation
        bad_gap = _make_gap("bad-zero-gap")
        bad_gap["cpu_seconds"] = 0.0
        bad_ledger = stage0_ledger.create_empty_ledger()
        bad_ledger["records"] = [bad_gap]
        errors = stage0_ledger.validate_ledger(bad_ledger)
        self.assertTrue(any("cpu_seconds=null" in e for e in errors), errors)

        # A valid unmeasured_gap with cpu_seconds=null must block M6 preflight even if confirmed spend is tiny
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "ledger.json"
            ledger = stage0_ledger.create_empty_ledger()
            ledger["records"] = [
                _make_run("tiny-local", 10.0),
                _make_gap("local-gap-1", platform="macos"),
            ]
            stage0_ledger.save_ledger_atomic(p, ledger)
            summary = stage0_ledger.summarize_ledger(ledger)
            self.assertFalse(summary["local_stage0"]["remaining_budget_certain"])
            self.assertIsNone(summary["local_stage0"]["remaining_cpu_hours_exact"])

            code, res = stage0_ledger.evaluate_preflight(p, mission="M6", required_cpu_hours=5.0)
            self.assertEqual(code, stage0_ledger.EXIT_BLOCKED_UNCERTAIN)
            self.assertFalse(res["approved"])
            self.assertEqual(res["verdict"], "BLOCKED_UNCERTAIN_BUDGET")

    def test_6_budget_exhaustion_blocks_m6_preflight(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "ledger.json"
            # 5.5 CPU-h spent -> only 4.5 CPU-h left < 5.0 CPU-h required for M6
            ledger = stage0_ledger.create_empty_ledger()
            ledger["records"] = [_make_run("heavy-local", 5.5 * 3600.0)]
            stage0_ledger.save_ledger_atomic(p, ledger)

            code, res = stage0_ledger.evaluate_preflight(p, mission="M6", required_cpu_hours=5.0)
            self.assertEqual(code, stage0_ledger.EXIT_BLOCKED_INSUFFICIENT)
            self.assertFalse(res["approved"])
            self.assertEqual(res["verdict"], "BLOCKED_INSUFFICIENT_BUDGET")

            # Lower requirement (4.0 CPU-h) is approved
            code2, res2 = stage0_ledger.evaluate_preflight(p, mission="M6-lean", required_cpu_hours=4.0)
            self.assertEqual(code2, stage0_ledger.EXIT_APPROVED)
            self.assertTrue(res2["approved"])

    def test_7_hygiene_and_schema_validation_rejects_local_paths_and_cycles(self):
        # Local absolute path leakage
        rec_path = _make_run("path-leak", 1.0)
        rec_path["notes"] = "Ran in /Users/alice/secret/project"
        l1 = stage0_ledger.create_empty_ledger()
        l1["records"] = [rec_path]
        errs1 = stage0_ledger.validate_ledger(l1)
        self.assertTrue(any("forbidden local absolute path" in e for e in errs1), errs1)

        # Superseded cycle
        l2 = stage0_ledger.create_empty_ledger()
        l2["records"] = [
            _make_snapshot("snap-a", 100.0, superseded_by="snap-b"),
            _make_snapshot("snap-b", 200.0, superseded_by="snap-a"),
        ]
        errs2 = stage0_ledger.validate_ledger(l2)
        self.assertTrue(any("cycle" in e for e in errs2), errs2)

        # Negative CPU
        rec_neg = _make_run("neg-1", -1.0)
        l3 = stage0_ledger.create_empty_ledger()
        l3["records"] = [rec_neg]
        errs3 = stage0_ledger.validate_ledger(l3)
        self.assertTrue(any("non-negative numeric cpu_seconds" in e for e in errs3), errs3)

        # Invalid JSON file fails preflight with EXIT_INVALID_LEDGER
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "corrupt.json"
            p.write_text("{not valid json", encoding="utf-8")
            code, res = stage0_ledger.evaluate_preflight(p)
            self.assertEqual(code, stage0_ledger.EXIT_INVALID_LEDGER)
            self.assertEqual(res["verdict"], "BLOCKED_INVALID_LEDGER")

    def test_8_run_measured_records_success_failure_descendant_cpu_and_sigterm(self):
        with tempfile.TemporaryDirectory() as td:
            ledger_path = pathlib.Path(td) / "stage0_ledger.json"
            stage0_ledger.save_ledger_atomic(ledger_path, stage0_ledger.create_empty_ledger())

            # (a) Successful run spawning a grandchild process that burns CPU
            child_script = (
                "import subprocess, sys; "
                "subprocess.check_call([sys.executable, '-c', 'sum(i*i for i in range(400000))'])"
            )
            p_ok = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "scripts" / "run_measured.py"),
                    "--step",
                    "grandchild-cpu",
                    "--ledger",
                    str(ledger_path),
                    "--run-id",
                    "test-run-ok",
                    "--mission",
                    "test",
                    "--",
                    sys.executable,
                    "-c",
                    child_script,
                ],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(p_ok.returncode, 0, msg=p_ok.stderr or p_ok.stdout)

            # (b) Failed run (exit code 7) must still be recorded in the ledger
            p_fail = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "scripts" / "run_measured.py"),
                    "--step",
                    "failing-step",
                    "--ledger",
                    str(ledger_path),
                    "--run-id",
                    "test-run-fail",
                    "--mission",
                    "test",
                    "--",
                    sys.executable,
                    "-c",
                    "sum(i*i for i in range(200000)); import sys; sys.exit(7)",
                ],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(p_fail.returncode, 7)

            # (c) Interrupted run (SIGTERM) must still record a ledger entry via try/finally
            proc_sig = subprocess.Popen(
                [
                    sys.executable,
                    str(ROOT / "scripts" / "run_measured.py"),
                    "--step",
                    "sigterm-step",
                    "--ledger",
                    str(ledger_path),
                    "--run-id",
                    "test-run-sigterm",
                    "--mission",
                    "test",
                    "--",
                    sys.executable,
                    "-c",
                    "import time; time.sleep(30)",
                ],
                cwd=str(ROOT),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            time.sleep(0.5)
            proc_sig.send_signal(signal.SIGTERM)
            proc_sig.communicate(timeout=15)
            self.assertEqual(proc_sig.returncode, 128 + signal.SIGTERM)

            data = stage0_ledger.load_ledger(ledger_path)
            by_id = {r["run_id"]: r for r in data["records"]}
            self.assertEqual(set(by_id.keys()), {"test-run-ok", "test-run-fail", "test-run-sigterm"})
            self.assertEqual(by_id["test-run-ok"]["exit_code"], 0)
            self.assertGreater(by_id["test-run-ok"]["cpu_seconds"], 0.0)
            self.assertEqual(by_id["test-run-fail"]["exit_code"], 7)
            self.assertGreater(by_id["test-run-fail"]["cpu_seconds"], 0.0)
            self.assertEqual(by_id["test-run-sigterm"]["exit_code"], 128 + signal.SIGTERM)

            summary = stage0_ledger.summarize_ledger(data)
            self.assertEqual(summary["local_stage0"]["failed_runs"], 2)
            self.assertGreater(summary["local_stage0"]["confirmed_cpu_seconds"], 0.0)

    def test_9_repository_stage0_ledger_integrity_and_m6_preflight(self):
        repo_ledger = ROOT / "results" / "stage0_cpu_ledger.json"
        data = stage0_ledger.load_ledger(repo_ledger)
        summary = stage0_ledger.summarize_ledger(data)
        local = summary["local_stage0"]

        # Linux latest snapshot (5092.570875 s) is active; handoff snapshot (4589.347602 s) is superseded
        self.assertAlmostEqual(
            local["by_platform"]["linux"]["confirmed_cpu_seconds"],
            5092.570875,
            places=6,
        )
        self.assertEqual(local["by_platform"]["linux"]["superseded_snapshots"], 1)

        # macOS includes at least the 91 migrated INDEX.md runs (1153.48 s) and 30 failed builds (562.76 s)
        self.assertGreaterEqual(local["by_platform"]["macos"]["active_runs"], 91)
        self.assertGreaterEqual(local["by_platform"]["macos"]["confirmed_cpu_seconds"], 1153.48)
        self.assertGreaterEqual(local["by_platform"]["macos"]["failed_runs"], 30)
        self.assertGreaterEqual(local["by_platform"]["macos"]["failed_runs_cpu_seconds"], 562.76)

        # GitHub Actions CI is kept separate
        self.assertTrue(summary["github_actions_ci"]["separate_from_local_stage0_budget"])

        # While unmeasured local gaps remain unresolved, M6 preflight must block (uncertain budget)
        if not local["remaining_budget_certain"]:
            code, res = stage0_ledger.evaluate_preflight(
                repo_ledger, mission="M6", required_cpu_hours=5.0
            )
            self.assertEqual(code, stage0_ledger.EXIT_BLOCKED_UNCERTAIN)
            self.assertFalse(res["approved"])
            self.assertEqual(res["verdict"], "BLOCKED_UNCERTAIN_BUDGET")


if __name__ == "__main__":
    unittest.main()
