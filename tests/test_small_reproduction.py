"""Small live computation reproduction & shared-cgroup enforcement tests."""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import independent_planar_check as ipc  # noqa: E402


class TestSmallComputationReproduction(unittest.TestCase):
    def test_shared_cgroup_enforcement_and_telemetry(self):
        runner = ROOT / "scripts" / "run_in_shared_cgroup.sh"
        self.assertTrue(runner.is_file())
        with tempfile.TemporaryDirectory() as td:
            tel_path = Path(td) / "telemetry.json"
            ledger_path = Path(td) / "ledger.json"
            proc = subprocess.run(
                [
                    str(runner),
                    "--telemetry-out",
                    str(tel_path),
                    "--ledger",
                    str(ledger_path),
                    "--",
                    "python3",
                    "-c",
                    "print(sum(i * i for i in range(1000)))",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(proc.stdout.strip(), "332833500")
            self.assertTrue(tel_path.is_file())
            tel = json.loads(tel_path.read_text(encoding="utf-8"))

            self.assertEqual(tel["exit_code"], 0)
            self.assertFalse(tel["oom_detected"])
            self.assertFalse(tel["budget_exceeded"])
            self.assertEqual(tel["slice_name"], "app-tammes17research.slice")

            for group_key in ("scope", "shared_slice"):
                grp = tel[group_key]
                self.assertEqual(grp["memory_max_bytes"], 8589934592)
                self.assertEqual(grp["memory_swap_max"], "0")
                self.assertEqual(grp["cpu_max"], "400000 100000")
                self.assertGreater(grp["memory_peak_bytes"], 0)
                self.assertIn("usage_usec", grp["cpu_stat"])
                self.assertFalse(grp["oom_detected"])

            self.assertIn("directories_bytes", tel["disk_usage"])
            self.assertGreater(tel["disk_usage"]["filesystem_free_bytes"], 0)

    def test_slice_bypass_is_rejected(self):
        runner = ROOT / "scripts" / "run_in_shared_cgroup.sh"
        p_cli = subprocess.run(
            [str(runner), "--slice", "custom-bypass.slice", "--", "echo", "bad"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(p_cli.returncode, 0)

        env = os.environ.copy()
        env["TAMMES17_RESEARCH_SLICE"] = "custom-bypass.slice"
        p_env = subprocess.run(
            [str(runner), "--", "echo", "bad"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(p_env.returncode, 0)

    def test_cpu_budget_auto_stop_before_overflow(self):
        runner = ROOT / "scripts" / "run_in_shared_cgroup.sh"
        with tempfile.TemporaryDirectory() as td:
            tel_path = Path(td) / "budget_tel.json"
            ledger_path = Path(td) / "budget_ledger.json"
            ledger_path.write_text(
                json.dumps({"baseline_cpu_seconds": 0.0, "entries": []}),
                encoding="utf-8",
            )
            proc = subprocess.run(
                [
                    str(runner),
                    "--telemetry-out",
                    str(tel_path),
                    "--ledger",
                    str(ledger_path),
                    "--budget-seconds",
                    "0.25",
                    "--",
                    "python3",
                    "-c",
                    "x = 0\nwhile True:\n  x = (x + 1) & 0xFFFF",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 124)
            tel = json.loads(tel_path.read_text(encoding="utf-8"))
            self.assertTrue(tel["budget_exceeded"])
            self.assertFalse(tel["oom_detected"])
            self.assertGreaterEqual(tel["new_cumulative_cpu_seconds"], 0.25)

    def test_concurrent_cpu_budget_is_serialized_without_overflow(self):
        runner = ROOT / "scripts" / "run_in_shared_cgroup.sh"
        with tempfile.TemporaryDirectory() as td:
            tel1_path = Path(td) / "t1.json"
            tel2_path = Path(td) / "t2.json"
            ledger_path = Path(td) / "conc_ledger.json"
            ledger_path.write_text(
                json.dumps({"baseline_cpu_seconds": 0.0, "entries": []}),
                encoding="utf-8",
            )
            procs = []
            for tel_p in (tel1_path, tel2_path):
                procs.append(
                    subprocess.Popen(
                        [
                            str(runner),
                            "--telemetry-out",
                            str(tel_p),
                            "--ledger",
                            str(ledger_path),
                            "--budget-seconds",
                            "0.35",
                            "--",
                            "python3",
                            "-c",
                            "x = 0\nwhile True:\n  x = (x + 1) & 0xFFFF",
                        ],
                        cwd=ROOT,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                )
            rcs = [p.wait(timeout=30) for p in procs]
            for p in procs:
                p.stdout.close()
                p.stderr.close()
            self.assertEqual(rcs, [124, 124])
            tel1 = json.loads(tel1_path.read_text(encoding="utf-8"))
            tel2 = json.loads(tel2_path.read_text(encoding="utf-8"))
            self.assertTrue(tel1["budget_exceeded"])
            self.assertTrue(tel2["budget_exceeded"])
            # Serialized execution: the second worker observes prior >= 0.35 and exits immediately.
            priors = sorted([tel1["prior_cumulative_cpu_seconds"], tel2["prior_cumulative_cpu_seconds"]])
            usages = sorted([tel1["usage_cpu_seconds"], tel2["usage_cpu_seconds"]])
            self.assertEqual(priors[0], 0.0)
            self.assertGreaterEqual(priors[1], 0.35)
            self.assertLess(usages[0], 0.25)
            self.assertGreaterEqual(usages[1], 0.35)

    def test_small_live_filter_vs_plantri_md5_n8_n9(self):
        c_src = ROOT / "scripts" / "independent_class_filter.c"
        c_bin = ROOT / "build" / "independent_class_filter"
        e_raw = ROOT / "vendor_upstream" / "tammes-15" / "code" / "impl1" / "enum" / "bin" / "plantri"
        e_md5 = ROOT / "vendor_upstream" / "tammes-15" / "code" / "impl1" / "enum" / "bin" / "plantri_md5"
        if not (e_raw.is_file() and e_md5.is_file()):
            self.skipTest("local vendor_upstream plantri binaries not present")

        c_bin.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["cc", "-O3", "-Wall", "-Wextra", "-o", str(c_bin), str(c_src)],
            check=True,
        )
        recorded = json.loads(
            (ROOT / "results" / "m1_stage0_controls.json").read_text(encoding="utf-8")
        )["independent_class_filter"]

        for n_str in ("8", "9"):
            p_raw = subprocess.run(
                [str(e_raw), "-p", n_str],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                check=True,
            )
            p_flt = subprocess.run(
                [str(c_bin)],
                input=p_raw.stdout,
                capture_output=True,
                check=True,
            )
            p_md5 = subprocess.run(
                [str(e_md5), "-p", "-f6", "-u", n_str],
                capture_output=True,
                text=True,
                check=True,
            )
            kv = dict(tok.split("=") for tok in p_flt.stdout.decode("utf-8").splitlines()[0].split())
            combined_md5 = p_md5.stdout + "\n" + p_md5.stderr
            m = re.search(r"(\d+)\s+polytopes generated", combined_md5)
            self.assertIsNotNone(m, f"missing plantri_md5 count in:\n{combined_md5}")
            pmd5_live_count = int(m.group(1))
            self.assertEqual(int(kv["in_class"]), pmd5_live_count)
            self.assertEqual(int(kv["total"]), recorded[n_str]["total"])
            self.assertEqual(int(kv["in_class"]), recorded[n_str]["in_class"])
            self.assertEqual(
                [int(kv["triquad"]), int(kv["pent"]), int(kv["hex"])],
                recorded[n_str]["bins"],
            )

    def test_streaming_check_on_existing_stage0_pc_files(self):
        raw_dir = ROOT / "outputs" / "raw"
        if not (raw_dir / "N15_n12.pc").is_file():
            self.skipTest("local Stage 0 .pc artifacts not present")

        summary = json.loads(
            (ROOT / "results" / "m1_stage0_controls.json").read_text(encoding="utf-8")
        )

        # Verify N15_n12..N16_n14 survivor files (<= 321 KiB total, <1s) using small streaming chunks
        for stem, min_hex in [
            ("N15_n12", 3),
            ("N15_n13", 2),
            ("N16_n12", 4),
            ("N16_n13", 3),
            ("N16_n14", 2),
        ]:
            pc_path = raw_dir / f"{stem}.pc"
            res = ipc.summarize_pc(pc_path, min_hex=min_hex, chunk_size=16384)
            rec = summary["independent_survivor_checks"][stem]
            self.assertEqual(res["total"], rec["total"], f"total mismatch for {stem}")
            self.assertEqual(res["in_class"], rec["in_class"])
            self.assertEqual(res["hex_ge_k"], rec["hex_ge_k"])
            self.assertEqual(res["sha256"], rec["sha256"])

        raw_n10 = raw_dir / "raw_n10.pc"
        if raw_n10.is_file():
            res10 = ipc.summarize_pc(raw_n10, min_hex=0, chunk_size=32768)
            rec10 = summary["independent_class_filter"]["10"]
            self.assertEqual(res10["total"], rec10["total"])
            self.assertEqual(res10["in_class"], rec10["in_class"])
            self.assertEqual(res10["class_bins_tq_pent_hex"], rec10["bins"])


if __name__ == "__main__":
    unittest.main()
