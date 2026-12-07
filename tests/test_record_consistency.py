"""Experiment record consistency & pure unit tests (no large binaries required)."""

import json
import tempfile
import unittest
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import independent_planar_check as ipc  # noqa: E402

HEADER = b">>planar_code<<"


def _encode_graph(adj_1based: list[list[int]]) -> bytes:
    buf = bytearray([len(adj_1based)])
    for nbrs in adj_1based:
        buf.extend(nbrs)
        buf.append(0)
    return bytes(buf)


class TestM1RecordConsistency(unittest.TestCase):
    def test_stage0_controls_json_internal_and_literature_consistency(self):
        summary_path = ROOT / "results" / "m1_stage0_controls.json"
        self.assertTrue(summary_path.is_file(), f"missing {summary_path}")
        data = json.loads(summary_path.read_text(encoding="utf-8"))

        # Independent C filter agreement with plantri_md5 -p -f6 for n=8..12
        for n_str, expected_class in [
            ("8", 151),
            ("9", 1006),
            ("10", 8150),
            ("11", 68728),
            ("12", 606838),
        ]:
            row = data["independent_class_filter"][n_str]
            self.assertEqual(row["in_class"], row["plantri_md5_count"])
            self.assertEqual(row["in_class"], expected_class)
            self.assertEqual(sum(row["bins"]), row["in_class"])

        # Recorded N=15 & N=16 tfilter controls vs mt0-svg & Kepinski Table 3.1
        expected_controls = {
            "N15_n12": (
                606838,
                5,
                "bdde51dd428ea36ade941f9b274888805d9807d0cfff7f399180b08a75084350",
            ),
            "N15_n13": (
                5447863,
                441,
                "68e81dd3467c63930561bc9d03c4c53dce5557cf00dcfd9039974c00e457c6c1",
            ),
            "N16_n12": (606838, 1, None),
            "N16_n13": (5447863, 19, None),
            "N16_n14": (49661857, 5215, None),
        }
        for key, (exp_total, exp_surv, exp_sha) in expected_controls.items():
            tf = data["tfilter_controls"][key]
            ind = data["independent_survivor_checks"][key]
            self.assertEqual(tf["total"], exp_total, f"total mismatch for {key}")
            self.assertEqual(tf["survivors"], exp_surv, f"survivor mismatch for {key}")
            if exp_sha is not None:
                self.assertEqual(tf["pc_sha256"], exp_sha)
                self.assertTrue(tf.get("upstream_sha256_match"))
            self.assertEqual(ind["total"], tf["survivors"])
            self.assertEqual(ind["sha256"], tf["pc_sha256"])
            self.assertEqual(ind["total"], ind["in_class"])
            self.assertEqual(ind["total"], ind["hex_ge_k"])

    def test_streaming_checker_has_no_read_bytes(self):
        src = (ROOT / "scripts" / "independent_planar_check.py").read_text(encoding="utf-8")
        self.assertNotIn("read_bytes(", src)

    def test_runner_and_scripts_hardening_invariants(self):
        cg_runner = (ROOT / "scripts" / "run_in_shared_cgroup.sh").read_text(encoding="utf-8")
        self.assertNotRegex(cg_runner, r"\bdu\s+-")
        self.assertIn('readonly SLICE="app-tammes17research.slice"', cg_runner)
        for rel in ("scripts/run_m1_stage0_controls.sh", "tests/test_small_reproduction.py"):
            content = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn("|| true", content, f"found forbidden '|| true' in {rel}")

    def test_danzer17_algebra_sympy_and_fraction_verifier(self):
        import subprocess

        proc = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "verify_danzer17_algebra.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
        self.assertIn("is_irreducible=True", proc.stdout)
        self.assertIn("<= -1/16", proc.stdout)

    def test_streaming_planar_check_synthetic_fixtures(self):
        # 1) Tetrahedron K4 (n=4, 4 triangles) + Triangular prism (n=6, 2 triangles + 3 quads)
        k4 = [[2, 3, 4], [3, 1, 4], [1, 2, 4], [1, 3, 2]]
        prism = [
            [4, 2, 3],
            [5, 3, 1],
            [6, 1, 2],
            [5, 1, 6],
            [6, 2, 4],
            [4, 3, 5],
        ]
        payload = HEADER + _encode_graph(k4) + _encode_graph(prism)

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "valid_stream.pc"
            p.write_bytes(payload)
            # Small chunk_size=7 exercises cross-chunk header, vertex, and record boundaries
            res = ipc.summarize_pc(p, min_hex=0, chunk_size=7)
            self.assertEqual(res["total"], 2)
            self.assertEqual(res["in_class"], 2)
            self.assertEqual(res["class_bins_tq_pent_hex"], [2, 0, 0])
            self.assertEqual(res["hex_ge_k"], 2)
            self.assertEqual(res["bytes_read"], len(payload))

            res_hex = ipc.summarize_pc(p, min_hex=1, chunk_size=7)
            self.assertEqual(res_hex["hex_ge_k"], 0)

            # Non-3-connected 2-cut graph (deg >= 3, planar, 2-connected, cut {1, 2})
            two_cut = [
                [3, 4, 6, 5],
                [4, 3, 5, 6],
                [1, 2, 4],
                [1, 3, 2],
                [1, 6, 2],
                [1, 2, 5],
            ]
            p_non3 = Path(td) / "non_3conn.pc"
            p_non3.write_bytes(HEADER + _encode_graph(two_cut))
            res_non3 = ipc.summarize_pc(p_non3, chunk_size=5)
            self.assertEqual(res_non3["total"], 1)
            self.assertEqual(res_non3["in_class"], 0)

            # Corrupt header and truncated EOF must raise ValueError
            p_bad_hdr = Path(td) / "bad_hdr.pc"
            p_bad_hdr.write_bytes(b"not_planar_code!")
            with self.assertRaises(ValueError):
                ipc.summarize_pc(p_bad_hdr)

            p_trunc = Path(td) / "trunc.pc"
            p_trunc.write_bytes(payload[:-3])
            with self.assertRaises(ValueError):
                ipc.summarize_pc(p_trunc, chunk_size=5)


if __name__ == "__main__":
    unittest.main()
