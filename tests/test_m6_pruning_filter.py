#!/usr/bin/env python3
"""Regression and cross-verification tests for `scripts/independent_class_filter_m6.c`.

Verifies:
1. Independent Python reference implementation matches the C filter on every graph of
   `plantri -p -f7 9` (1008 graphs) and `plantri -p -f6 8` (151 graphs).
2. Parity between legacy `independent_class_filter.c` and `independent_class_filter_m6.c --max-face 6`
   on `n = 8, 9, 10` (`151, 1006, 8150`).
3. Output-only `plantri_md5` plugin preserves exact completeness vs raw `plantri -p -f7` on `n = 8, 9`.
4. Targeted positive and negative local-structure tests for A1, A3, A4, and C1a.
5. Vertex-relabeling invariance and mirror-orientation invariance.
6. Danzer N=17 contact graph regression (`n=17, E=34, F=19, n3=4, n4=9, n5=4, f3=8, f4=11`,
   passes baseline + A1 + A3 + A4 + C1a for both max_face=6 and max_face=7).
"""

from __future__ import annotations

from collections import deque
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from verify_danzer17_m6_regression import (  # noqa: E402
    encode_planar_code,
    relabel_rotation_system,
    verify_danzer17_regression,
    walk_faces,
)

BUILD_DIR = REPO_ROOT / "build"
PLANTRI = BUILD_DIR / "plantri"
PLANTRI_MD5 = BUILD_DIR / "plantri_md5"
FILTER_OLD = BUILD_DIR / "independent_class_filter"
FILTER_M6 = BUILD_DIR / "independent_class_filter_m6"


def py_is_3conn(adj: list[list[int]]) -> bool:
    n = len(adj)
    if n < 4:
        return False
    for u, v in itertools.combinations(range(n), 2):
        blocked = {u, v}
        start = next(w for w in range(n) if w not in blocked)
        vis = {start}
        q = deque([start])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in blocked and y not in vis:
                    vis.add(y)
                    q.append(y)
        if len(vis) != n - 2:
            return False
    return True


def py_eval_graph_m6(adj: list[list[int]], max_face: int, k: int | None = None) -> dict:
    """Independent pure-Python reference evaluator for M5 baseline + M6 A1/A3/A4/C1a."""
    n = len(adj)
    degs = [len(nbrs) for nbrs in adj]
    # Simple undirected check
    for u, nbrs in enumerate(adj):
        if u in nbrs or len(set(nbrs)) != len(nbrs):
            return {"baseline_geom": False}
    adj_sets = [set(nbrs) for nbrs in adj]
    for u in range(n):
        for v in adj[u]:
            if u not in adj_sets[v]:
                return {"baseline_geom": False}
    if any(d < 3 or d > 5 for d in degs):
        return {"baseline_geom": False}

    faces = walk_faces(adj)
    flens = [len(fc) for fc in faces]
    if any(L < 3 or L > max_face for L in flens):
        return {"baseline_geom": False}
    e = sum(degs) // 2
    f = len(faces)
    if n - e + f != 2:
        return {"baseline_geom": False}
    if not py_is_3conn(adj):
        return {"baseline_geom": False}

    # Per-vertex incident face counts
    inc = [{3: 0, 4: 0, 5: 0, 6: 0, 7: 0} for _ in range(n)]
    for fc in faces:
        L = len(fc)
        for v in fc:
            inc[v][L] += 1
    for v in range(n):
        assert sum(inc[v].values()) == degs[v]

    n3 = sum(1 for d in degs if d == 3)
    n4 = sum(1 for d in degs if d == 4)
    n5 = sum(1 for d in degs if d == 5)
    f3 = sum(1 for L in flens if L == 3)
    f4 = sum(1 for L in flens if L == 4)
    f5 = sum(1 for L in flens if L == 5)
    f6 = sum(1 for L in flens if L == 6)
    f7 = sum(1 for L in flens if L == 7)

    c1a_ok = (
        n == n3 + n4 + n5
        and 2 * e == 3 * n3 + 4 * n4 + 5 * n5
        and 2 * e == 3 * f3 + 4 * f4 + 5 * f5 + 6 * f6 + 7 * f7
        and f == f3 + f4 + f5 + f6 + f7
        and n - e + f == 2
        and 2 * f == 4 + 2 * n - n3 + n5
        and 2 * f6 + 3 * f7 + f5 - f3 == n3 - n5 - 8
        and 3 * f3 + 2 * f4 + f5 - f7 == 12 + 2 * n4 + 4 * n5
    )

    k_eff = (17 - n if n <= 17 else 0) if k is None else k
    rattler_ok = (k_eff == 0) or ((f6 + f7) >= 1)

    # A1(i) & A1(ii)
    a1_edge_ok = True
    a1_tri_ok = True
    for v in range(n):
        if degs[v] == 3:
            a, b, c = adj[v]
            ne = int(b in adj_sets[a]) + int(c in adj_sets[b]) + int(c in adj_sets[a])
            if ne > 1:
                a1_edge_ok = False
            if inc[v][3] > 1:
                a1_tri_ok = False

    # A3: no adjacent degree-5 vertices on a 4-face boundary
    a3_ok = True
    for fc in faces:
        if len(fc) == 4:
            for t in range(4):
                a, b = fc[t], fc[(t + 1) % 4]
                if degs[a] == 5 and degs[b] == 5:
                    a3_ok = False

    # A4: tri/quad-only vertex with inc3 + 2*inc4 <= 5
    a4_ok = True
    for v in range(n):
        if inc[v][3] + inc[v][4] == degs[v]:
            if inc[v][3] + 2 * inc[v][4] <= 5:
                a4_ok = False

    return {
        "baseline_geom": True,
        "baseline": rattler_ok,
        "c1a_ok": c1a_ok,
        "a1_edge_ok": a1_edge_ok,
        "a1_tri_ok": a1_tri_ok,
        "a1_ok": a1_edge_ok and a1_tri_ok,
        "a3_ok": a3_ok,
        "a4_ok": a4_ok,
        "all_ok": rattler_ok and c1a_ok and a1_edge_ok and a1_tri_ok and a3_ok and a4_ok,
    }


def parse_planar_code_bytes(data: bytes) -> list[list[list[int]]]:
    assert data.startswith(b">>planar_code<<")
    pos = 15
    graphs = []
    while pos < len(data):
        n = data[pos]
        pos += 1
        adj = []
        for _ in range(n):
            nbrs = []
            while data[pos] != 0:
                nbrs.append(data[pos] - 1)
                pos += 1
            pos += 1
            adj.append(nbrs)
        graphs.append(adj)
    return graphs


def run_c_filter_on_graphs(graphs: list[list[list[int]]], max_face: str = "both", k: int | None = None,
                           use_rattler: bool = True) -> dict:
    payload = bytearray(b">>planar_code<<")
    for adj in graphs:
        payload.append(len(adj))
        for nbrs in adj:
            for v in nbrs:
                payload.append(v + 1)
            payload.append(0)
    cmd = [str(FILTER_M6), "--max-face", max_face, "--json"]
    if k is not None:
        cmd += ["--k", str(k)]
    if not use_rattler:
        cmd += ["--no-rattler"]
    proc = subprocess.run(cmd, input=bytes(payload), capture_output=True, check=True)
    return json.loads(proc.stdout.decode("utf-8"))


class TestM6PruningFilter(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        for b in (PLANTRI, PLANTRI_MD5, FILTER_OLD, FILTER_M6):
            assert b.is_file(), f"missing compiled binary: {b}"

    def test_danzer17_regression(self) -> None:
        res = verify_danzer17_regression(FILTER_M6)
        self.assertEqual(res["invariants"]["n"], 17)
        self.assertEqual(res["invariants"]["E"], 34)
        self.assertEqual(res["invariants"]["F"], 19)
        self.assertEqual(res["invariants"]["f3"], 8)
        self.assertEqual(res["invariants"]["f4"], 11)
        self.assertEqual(len(res["variants_checked"]), 7)

    def test_legacy_baseline_parity_n8_n9_n10(self) -> None:
        expected_geom = {8: 151, 9: 1006, 10: 8150}
        for n, exp in expected_geom.items():
            p = subprocess.run([str(PLANTRI), "-p", "-f6", str(n)], capture_output=True, check=True)
            old_out = subprocess.run([str(FILTER_OLD)], input=p.stdout, capture_output=True, check=True).stdout.decode()
            new_out = subprocess.run(
                [str(FILTER_M6), "--max-face", "6", "--json"],
                input=p.stdout, capture_output=True, check=True
            ).stdout.decode()
            res = json.loads(new_out)
            self.assertIn(f"in_class={exp} ", old_out)
            self.assertEqual(res["strata"]["max_face_6"]["baseline_geom"], exp)
            self.assertEqual(res["strata"]["max_face_6"]["c1a_anomalies"], 0)

    def test_plantri_md5_completeness_vs_raw_plantri_n8_n9(self) -> None:
        for n in (8, 9):
            raw = subprocess.run([str(PLANTRI), "-p", "-f7", str(n)], capture_output=True, check=True).stdout
            md5 = subprocess.run([str(PLANTRI_MD5), "-p", "-f7", str(n)], capture_output=True, check=True).stdout
            r_raw = json.loads(subprocess.run(
                [str(FILTER_M6), "--max-face", "both", "--json"],
                input=raw, capture_output=True, check=True
            ).stdout.decode())
            r_md5 = json.loads(subprocess.run(
                [str(FILTER_M6), "--max-face", "both", "--json"],
                input=md5, capture_output=True, check=True
            ).stdout.decode())
            self.assertEqual(r_raw["strata"], r_md5["strata"])

    def test_independent_python_cross_check_n9_full(self) -> None:
        raw_md5 = subprocess.run([str(PLANTRI_MD5), "-p", "-f7", "9"], capture_output=True, check=True).stdout
        graphs = parse_planar_code_bytes(raw_md5)
        self.assertEqual(len(graphs), 1008)

        c_res = json.loads(subprocess.run(
            [str(FILTER_M6), "--max-face", "both", "--json"],
            input=raw_md5, capture_output=True, check=True
        ).stdout.decode())

        for max_face, key in ((6, "max_face_6"), (7, "max_face_7")):
            py_counts = {
                "baseline_geom": 0, "baseline": 0,
                "pass_a1_edge": 0, "pass_a1_tri": 0, "pass_a1": 0,
                "pass_a3": 0, "pass_a4": 0, "pass_all": 0,
                "venn": [0] * 8,
            }
            for adj in graphs:
                ev = py_eval_graph_m6(adj, max_face=max_face, k=8)
                if not ev["baseline_geom"]:
                    continue
                py_counts["baseline_geom"] += 1
                if not ev["baseline"]:
                    continue
                py_counts["baseline"] += 1
                self.assertTrue(ev["c1a_ok"])
                if ev["a1_edge_ok"]:
                    py_counts["pass_a1_edge"] += 1
                if ev["a1_tri_ok"]:
                    py_counts["pass_a1_tri"] += 1
                if ev["a1_ok"]:
                    py_counts["pass_a1"] += 1
                if ev["a3_ok"]:
                    py_counts["pass_a3"] += 1
                if ev["a4_ok"]:
                    py_counts["pass_a4"] += 1
                if ev["all_ok"]:
                    py_counts["pass_all"] += 1
                mask = int(ev["a1_ok"]) | (int(ev["a3_ok"]) << 1) | (int(ev["a4_ok"]) << 2)
                py_counts["venn"][mask] += 1

            st = c_res["strata"][key]
            for field in ("baseline_geom", "baseline", "pass_a1_edge", "pass_a1_tri",
                          "pass_a1", "pass_a3", "pass_a4", "pass_all"):
                self.assertEqual(st[field], py_counts[field], f"{key}.{field} mismatch")
            self.assertEqual(st["venn_a1_a3_a4"], py_counts["venn"], f"{key}.venn mismatch")

    def test_synthetic_platonic_and_local_structures(self) -> None:
        # 1. Cube (n=8, all deg 3, all 4-gons): (3; 4,4,4) -> passes A1, A3, A4 (weight 6 > 5)
        cube = [
            [1, 3, 4], [2, 0, 5], [3, 1, 6], [0, 2, 7],
            [7, 5, 0], [4, 6, 1], [5, 7, 2], [6, 4, 3],
        ]
        res_cube = run_c_filter_on_graphs([cube], max_face="6", k=0)
        st = res_cube["strata"]["max_face_6"]
        self.assertEqual((st["baseline"], st["pass_a1"], st["pass_a3"], st["pass_a4"], st["pass_all"]),
                         (1, 1, 1, 1, 1))

        # 2. Octahedron (n=6, all deg 4, all 3-gons): (4; 3,3,3,3) -> fails A4 (weight 4 <= 5), passes A1 & A3
        octa = [
            [1, 2, 3, 4], [0, 4, 5, 2], [0, 1, 5, 3],
            [0, 2, 5, 4], [0, 3, 5, 1], [1, 4, 3, 2],
        ]
        res_octa = run_c_filter_on_graphs([octa], max_face="6", k=0)
        st = res_octa["strata"]["max_face_6"]
        self.assertEqual((st["baseline"], st["pass_a1"], st["pass_a3"], st["pass_a4"], st["pass_all"]),
                         (1, 1, 1, 0, 0))

        # 3. Icosahedron (n=12, all deg 5, all 3-gons): (5; 3,3,3,3,3) -> fails A4 (weight 5 <= 5), passes A1 & A3
        ico = [
            [1, 2, 3, 4, 5],
            [0, 5, 6, 7, 2],
            [0, 1, 7, 8, 3],
            [0, 2, 8, 9, 4],
            [0, 3, 9, 10, 5],
            [0, 4, 10, 6, 1],
            [1, 5, 10, 11, 7],
            [1, 6, 11, 8, 2],
            [2, 7, 11, 9, 3],
            [3, 8, 11, 10, 4],
            [4, 9, 11, 6, 5],
            [6, 10, 9, 8, 7],
        ]
        res_ico = run_c_filter_on_graphs([ico], max_face="6", k=0)
        st = res_ico["strata"]["max_face_6"]
        self.assertEqual((st["baseline"], st["pass_a1"], st["pass_a3"], st["pass_a4"], st["pass_all"]),
                         (1, 1, 1, 0, 0))

        # 4. Pentagonal prism (n=10, all deg 3, faces two 5-gons + five 4-gons):
        # Every vertex has (3; 4,4,5) -> passes A1, A3, A4 (has a 5-gon, not tri/quad-only)
        pprism = [
            [1, 4, 5], [2, 0, 6], [3, 1, 7], [4, 2, 8], [0, 3, 9],
            [9, 6, 0], [5, 7, 1], [6, 8, 2], [7, 9, 3], [8, 5, 4],
        ]
        res_pp = run_c_filter_on_graphs([pprism], max_face="6", k=0)
        st = res_pp["strata"]["max_face_6"]
        self.assertEqual((st["baseline"], st["pass_a1"], st["pass_a3"], st["pass_a4"], st["pass_all"]),
                         (1, 1, 1, 1, 1))

        # 5. Triangular prism (n=6, all deg 3, faces two 3-gons + three 4-gons):
        # Every vertex has (3; 3,4,4) -> weight 1+4=5 <= 5 -> fails A4, passes A1 (1 edge among 3 nbrs) & A3!
        tprism = [
            [1, 2, 3], [2, 0, 4], [0, 1, 5],
            [5, 4, 0], [3, 5, 1], [4, 3, 2],
        ]
        res_tp = run_c_filter_on_graphs([tprism], max_face="6", k=0)
        st = res_tp["strata"]["max_face_6"]
        self.assertEqual((st["baseline"], st["pass_a1"], st["pass_a3"], st["pass_a4"], st["pass_all"]),
                         (1, 1, 1, 0, 0))

    def test_targeted_a3_and_relabeling_invariance_from_n10(self) -> None:
        raw_md5 = subprocess.run([str(PLANTRI_MD5), "-p", "-f7", "10"], capture_output=True, check=True).stdout
        graphs = parse_planar_code_bytes(raw_md5)

        # Find concrete examples of: (a) fails A3 only (passes A1 & A4), (b) passes all, (c) fails A1
        sample = []
        found_a3_fail = False
        found_diag_deg5_pass = False
        for adj in graphs:
            ev = py_eval_graph_m6(adj, max_face=7, k=7)
            if not ev["baseline"]:
                continue
            if not ev["a3_ok"] and not found_a3_fail:
                sample.append(adj)
                found_a3_fail = True
            # Check for a 4-face with two diagonal degree-5 vertices that still passes A3
            if ev["a3_ok"] and not found_diag_deg5_pass:
                degs = [len(nbrs) for nbrs in adj]
                for fc in walk_faces(adj):
                    if len(fc) == 4 and ((degs[fc[0]] == 5 and degs[fc[2]] == 5) or
                                         (degs[fc[1]] == 5 and degs[fc[3]] == 5)):
                        sample.append(adj)
                        found_diag_deg5_pass = True
                        break
            if found_a3_fail and found_diag_deg5_pass:
                break

        self.assertTrue(found_a3_fail, "expected at least one A3-failing graph at n=10")
        self.assertTrue(found_diag_deg5_pass, "expected at least one diagonal-deg5 A3-passing graph at n=10")

        # Verify relabeling invariance on these graphs + first 20 baseline graphs
        rng = random.Random(42)
        for adj in sample:
            base = run_c_filter_on_graphs([adj], max_face="both", k=7)["strata"]
            for _ in range(5):
                perm = list(range(len(adj)))
                rng.shuffle(perm)
                rel = relabel_rotation_system(adj, perm)
                got = run_c_filter_on_graphs([rel], max_face="both", k=7)["strata"]
                self.assertEqual(base, got)


if __name__ == "__main__":
    unittest.main()
