"""Small live computation reproduction & shared-cgroup enforcement tests."""

import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import independent_planar_check as ipc  # noqa: E402


class TestSmallComputationReproduction(unittest.TestCase):
    def test_shared_cgroup_enforcement_and_telemetry(self):
        runner = ROOT / "scripts" / "run_in_shared_cgroup.sh"
        self.assertTrue(runner.is_file())
        with tempfile.TemporaryDirectory() as td:
            tel_path = Path(td) / "telemetry.json"
            proc = subprocess.run(
                [
                    str(runner),
                    "--telemetry-out",
                    str(tel_path),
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
            cmd = (
                f'"{e_raw}" -p {n_str} 2>/dev/null | "{c_bin}" && '
                f'"{e_md5}" -p -f6 -u {n_str} 2>&1 || true'
            )
            out = subprocess.check_output(["bash", "-c", cmd], text=True)
            lines = out.splitlines()
            kv = dict(tok.split("=") for tok in lines[0].split())
            m = re.search(r"(\d+)\s+polytopes generated", out)
            self.assertIsNotNone(m, f"missing plantri_md5 count in:\n{out}")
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

        # Verify raw_n10.pc (1.6 MiB) matches recorded n=10 counts
        raw_n10 = raw_dir / "raw_n10.pc"
        if raw_n10.is_file():
            res10 = ipc.summarize_pc(raw_n10, min_hex=0, chunk_size=32768)
            rec10 = summary["independent_class_filter"]["10"]
            self.assertEqual(res10["total"], rec10["total"])
            self.assertEqual(res10["in_class"], rec10["in_class"])
            self.assertEqual(res10["class_bins_tq_pent_hex"], rec10["bins"])


if __name__ == "__main__":
    unittest.main()
