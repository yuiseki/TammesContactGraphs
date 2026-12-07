import json
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class TestM1Stage0Controls(unittest.TestCase):
    def test_control_json_exists_and_matches_literature(self):
        summary_path = ROOT / "results" / "m1_stage0_controls.json"
        self.assertTrue(summary_path.is_file(), f"missing {summary_path}")
        data = json.loads(summary_path.read_text())

        # Independent C class filter agrees identically with plantri_md5 -p -f6 for n=8..12
        for n_str, expected_class in [("8", 151), ("9", 1006), ("10", 8150), ("11", 68728), ("12", 606838)]:
            row = data["independent_class_filter"][n_str]
            self.assertEqual(row["in_class"], row["plantri_md5_count"], f"mismatch at n={n_str}")
            self.assertEqual(row["in_class"], expected_class, f"unexpected class count at n={n_str}")

        # N=15 controls match mt0-svg/tammes-15 stageA_parts.txt sha256 and counts
        n15_12 = data["tfilter_controls"]["N15_n12"]
        self.assertEqual(n15_12["total"], 606838)
        self.assertEqual(n15_12["survivors"], 5)
        self.assertEqual(
            n15_12["pc_sha256"],
            "bdde51dd428ea36ade941f9b274888805d9807d0cfff7f399180b08a75084350",
        )

        n15_13 = data["tfilter_controls"]["N15_n13"]
        self.assertEqual(n15_13["total"], 5447863)
        self.assertEqual(n15_13["survivors"], 441)
        self.assertEqual(
            n15_13["pc_sha256"],
            "68e81dd3467c63930561bc9d03c4c53dce5557cf00dcfd9039974c00e457c6c1",
        )

        # N=16 controls match Kepinski Table 3.1 counts
        n16_12 = data["tfilter_controls"]["N16_n12"]
        self.assertEqual(n16_12["total"], 606838)
        self.assertEqual(n16_12["survivors"], 1)

        n16_13 = data["tfilter_controls"]["N16_n13"]
        self.assertEqual(n16_13["total"], 5447863)
        self.assertEqual(n16_13["survivors"], 19)

        n16_14 = data["tfilter_controls"]["N16_n14"]
        self.assertEqual(n16_14["total"], 49661857)
        self.assertEqual(n16_14["survivors"], 5215)

        # Independent Python checker verified all survivors across all five M1 Stage 0 controls
        for key in ["N15_n12", "N15_n13", "N16_n12", "N16_n13", "N16_n14"]:
            ind = data["independent_survivor_checks"][key]
            tf = data["tfilter_controls"][key]
            self.assertEqual(ind["total"], tf["survivors"], f"survivor count mismatch at {key}")
            self.assertEqual(ind["sha256"], tf["pc_sha256"], f"sha256 mismatch at {key}")
            self.assertEqual(ind["total"], ind["in_class"], f"in_class mismatch at {key}")
            self.assertEqual(ind["total"], ind["hex_ge_k"], f"hex_ge_k mismatch at {key}")

    def test_independent_python_and_c_filters_match_on_n10(self):
        c_bin = ROOT / "build" / "independent_class_filter"
        plantri = ROOT / "vendor_upstream" / "tammes-15" / "code" / "impl1" / "enum" / "bin" / "plantri"
        pc_out = ROOT / "outputs" / "raw" / "raw_n10.pc"
        if not (c_bin.is_file() and plantri.is_file() and pc_out.is_file()):
            self.skipTest("local upstream binaries/raw_n10.pc not present")
        res = subprocess.run(["python3", str(ROOT / "scripts" / "independent_planar_check.py"), str(pc_out)],
                             capture_output=True, text=True, check=True)
        parsed = json.loads(res.stdout)
        summary = json.loads((ROOT / "results" / "m1_stage0_controls.json").read_text())
        self.assertEqual(parsed["total"], 32300)
        self.assertEqual(parsed["in_class"], summary["independent_class_filter"]["10"]["in_class"])


if __name__ == "__main__":
    unittest.main()
