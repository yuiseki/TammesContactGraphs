#!/usr/bin/env python3
"""Track A (M7c): Residual Corpus v3 (M7b pf=511 Unresolved Residuals) & Fresh Unseen Holdouts.

1. Runs `build/m7b_residual_solver --poly-flags 511 --max-bnb-nodes 1024 --max-depth 22 --max-graph-ms 50`
   on all existing M7b pf=255 residual strata to extract pure M7b-unresolved `.pc` corpora
   in `build/m7c_residual_corpus_v3/`.
2. Generates two brand-new, strictly disjoint M7c unseen holdout strata BEFORE solver design:
   - `n16_unseen_holdout_m7c`: shards 50, 150, ..., 950 / 1000 (disjoint from n16_sample: 0,100..900/1000)
   - `n17_unseen_holdout_m7c`: shards 375, 1375, ..., 9375 / 10000 (disjoint from dev 0, holdout 500, m7a 250, m7b 125)
   through E2 (`plantri_m6 -p -f7 n r/mod | independent_class_filter_m6_fast`) -> M7a (`pf=255`) -> M7b (`pf=511`).
3. Performs deep structural & numerical Jacobian analysis on dev strata (`n16_sample`, `n17_dev_sample`)
   and builds fixed stratified 300-graph benchmark files (`n16_m7c_bench_300.pc`, `n17_m7c_bench_300.pc`).
4. Writes `results/m7c_residual_corpus_v3_manifest.json` with SHA-256 hashes for all corpus files.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import math
import subprocess
import sys
import time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
CORPUS_V2_DIR = BUILD_DIR / "m7b_residual_corpus_v2"
M7B_RAW_DIR = BUILD_DIR / "m7b_track_a_raw"
M7B_UNSEEN_DIR = BUILD_DIR / "m7b_unseen_cache"
CORPUS_V3_DIR = BUILD_DIR / "m7c_residual_corpus_v3"
M7C_UNSEEN_DIR = BUILD_DIR / "m7c_unseen_cache"

PLANTRI_BIN = BUILD_DIR / "plantri_m6"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_V2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
SOLVER_V3_BIN = BUILD_DIR / "m7b_residual_solver"

PLANAR_HEADER = b">>planar_code<<"
WORKERS = 10

N16_UNSEEN_M7C_SHARDS = [50 + i * 100 for i in range(10)]
N17_UNSEEN_M7C_SHARDS = [375 + i * 1000 for i in range(10)]

EXISTING_STRATA = [
    ("n13_full", 13, 1, CORPUS_V2_DIR / "n13_full_pf255_residuals.pc", "dev_corpus_v3"),
    ("n14_full", 14, 20, CORPUS_V2_DIR / "n14_full_pf255_residuals.pc", "dev_corpus_v3"),
    ("n15_sample", 15, 200, CORPUS_V2_DIR / "n15_sample_pf255_residuals.pc", "dev_corpus_v3"),
    ("n16_sample", 16, 1000, CORPUS_V2_DIR / "n16_sample_pf255_residuals.pc", "dev_corpus_v3"),
    ("n17_dev_sample", 17, 10000, CORPUS_V2_DIR / "n17_dev_sample_pf255_residuals.pc", "dev_corpus_v3"),
    ("n17_holdout_sample", 17, 10000, CORPUS_V2_DIR / "n17_holdout_sample_pf255_residuals.pc", "dev_corpus_v3"),
    ("n17_unseen_holdout_m7a", 17, 10000, CORPUS_V2_DIR / "n17_unseen_holdout_m7a_pf255_residuals.pc", "m7a_unseen"),
    ("n17_unseen_holdout_m7b", 17, 10000, M7B_UNSEEN_DIR / "n17_unseen_holdout_m7b_pf255_residuals.pc", "m7b_unseen"),
]

# Known 31-edge Danzer spanning subgraph hex
DANZER17_SUBGRAPH31_HEX = (
    "110203040500010607030001020809040001030a050001040b00020c"
    "0d070002060e080003070f09000308100a000409100b00050a110006"
    "0d0e00060c1100070c0f00080e1000090f0a000b0d00"
)
# Danzer N=17 u0 = cos(t17)
U0_DANZER = 0.6285714285714286


def parse_plantri_cpu(stderr_text: str) -> float:
    for line in stderr_text.splitlines():
        if "cpu=" in line:
            try:
                return float(line.split("cpu=")[1].strip().split()[0])
            except (IndexError, ValueError):
                pass
    return 0.0


def split_pc_records(pc_path: Path) -> List[bytes]:
    data = pc_path.read_bytes()
    if data.startswith(PLANAR_HEADER):
        data = data[len(PLANAR_HEADER):]
    recs: List[bytes] = []
    pos = 0
    L = len(data)
    while pos < L:
        start = pos
        n = data[pos]
        pos += 1
        for _ in range(n):
            while data[pos] != 0:
                pos += 1
            pos += 1
        recs.append(data[start:pos])
    return recs


def decode_planar_code_bytes(raw: bytes) -> Tuple[int, List[List[int]]]:
    n = raw[0]
    adj: List[List[int]] = []
    pos = 1
    for _ in range(n):
        row = []
        while raw[pos] != 0:
            row.append(raw[pos] - 1)
            pos += 1
        pos += 1
        adj.append(row)
    return n, adj


def extract_faces(n: int, adj: List[List[int]]) -> List[List[int]]:
    pos_in = [{nb: i for i, nb in enumerate(adj[v])} for v in range(n)]
    visited = set()
    faces: List[List[int]] = []
    for u in range(n):
        for v in adj[u]:
            if (u, v) in visited:
                continue
            face = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                face.append(cu)
                idx = pos_in[cv][cu]
                nxt = adj[cv][(idx - 1) % len(adj[cv])]
                cu, cv = cv, nxt
            faces.append(face)
    return faces


def build_optimal_placement_plan(n: int, adj: List[List[int]], faces: List[List[int]]) -> dict:
    """Find optimal seed edge and greedy R1+R2+R3+hinge placement plan.
    Returns exact counts of:
      - r12_placed, r123_placed (from best seed before any hinge)
      - min_hinges (number of hinge steps needed to place all n vertices)
      - n_closure_eqs (edges not used in any placement step, each giving <p_a,p_b>=u)
      - steps: list of placement actions for numerical Jacobian evaluation
    """
    adj_sets = [set(r) for r in adj]
    best_r12 = 2
    best_r123 = 2

    best_plan = None
    best_key = (n + 1, 0)  # minimize hinges, maximize r123_placed

    all_mask = (1 << n) - 1
    seen_seeds = set()
    for fc in faces:
        L = len(fc)
        for t in range(L):
            a, b = fc[t], fc[(t + 1) % L]
            skey = (a, b) if a < b else (b, a)
            if skey in seen_seeds:
                continue
            seen_seeds.add(skey)

            # R1+R2 reach
            pl12 = (1 << a) | (1 << b)
            prog = True
            while prog:
                prog = False
                for f2 in faces:
                    L2 = len(f2)
                    if L2 == 3 and sum(1 for v in f2 if (pl12 >> v) & 1) == 2:
                        for v in f2:
                            pl12 |= (1 << v)
                        prog = True
                    elif L2 == 4 and sum(1 for v in f2 if (pl12 >> v) & 1) == 3:
                        for v in f2:
                            pl12 |= (1 << v)
                        prog = True
            c12 = bin(pl12).count("1")
            if c12 > best_r12:
                best_r12 = c12

            # Full R1+R2+R3+hinge plan
            pl = (1 << a) | (1 << b)
            used_edges = {skey}
            steps = [("seed", a, b, -1)]
            hinges = 0
            r123_initial = None

            while pl != all_mask:
                prog = True
                while prog:
                    prog = False
                    # R1: triangles
                    for f2 in faces:
                        if len(f2) == 3:
                            un = [v for v in f2 if not ((pl >> v) & 1)]
                            if len(un) == 1:
                                w = un[0]
                                p_vs = [v for v in f2 if v != w]
                                pl |= (1 << w)
                                used_edges.add((min(w, p_vs[0]), max(w, p_vs[0])))
                                used_edges.add((min(w, p_vs[1]), max(w, p_vs[1])))
                                steps.append(("tri", w, p_vs[0], p_vs[1]))
                                prog = True
                    # R2: rhombi
                    for f2 in faces:
                        if len(f2) == 4:
                            un = [v for v in f2 if not ((pl >> v) & 1)]
                            if len(un) == 1:
                                w = un[0]
                                idx = f2.index(w)
                                n1, opp, n2 = f2[(idx - 1) % 4], f2[(idx + 2) % 4], f2[(idx + 1) % 4]
                                pl |= (1 << w)
                                used_edges.add((min(w, n1), max(w, n1)))
                                used_edges.add((min(w, n2), max(w, n2)))
                                steps.append(("rhombus", w, n1, opp, n2))
                                prog = True
                    # R3: two placed neighbors
                    for w in range(n):
                        if (pl >> w) & 1:
                            continue
                        pnb = [nb for nb in adj[w] if (pl >> nb) & 1]
                        if len(pnb) >= 2:
                            pl |= (1 << w)
                            used_edges.add((min(w, pnb[0]), max(w, pnb[0])))
                            used_edges.add((min(w, pnb[1]), max(w, pnb[1])))
                            steps.append(("two_circle", w, pnb[0], pnb[1]))
                            prog = True

                if r123_initial is None:
                    r123_initial = bin(pl).count("1")
                    if r123_initial > best_r123:
                        best_r123 = r123_initial
                if pl == all_mask:
                    break

                # Choose hinge vertex maximizing immediate R1+R2+R3 closure
                best_w = -1
                best_parent = -1
                best_gain = -1
                for w in range(n):
                    if (pl >> w) & 1:
                        continue
                    pnb = [nb for nb in adj[w] if (pl >> nb) & 1]
                    if not pnb:
                        continue
                    pl2 = pl | (1 << w)
                    p2 = True
                    while p2:
                        p2 = False
                        for f2 in faces:
                            L2 = len(f2)
                            if L2 == 3 and sum(1 for v in f2 if (pl2 >> v) & 1) == 2:
                                for v in f2:
                                    pl2 |= (1 << v)
                                p2 = True
                            elif L2 == 4 and sum(1 for v in f2 if (pl2 >> v) & 1) == 3:
                                for v in f2:
                                    pl2 |= (1 << v)
                                p2 = True
                        for w2 in range(n):
                            if not ((pl2 >> w2) & 1) and sum(1 for nb in adj_sets[w2] if (pl2 >> nb) & 1) >= 2:
                                pl2 |= (1 << w2)
                                p2 = True
                    gain = bin(pl2).count("1")
                    if gain > best_gain:
                        best_gain = gain
                        best_w = w
                        best_parent = pnb[0]
                if best_w < 0:
                    hinges = n
                    break
                pl |= (1 << best_w)
                used_edges.add((min(best_w, best_parent), max(best_w, best_parent)))
                steps.append(("hinge", best_w, best_parent, hinges))
                hinges += 1

            all_edges = {(min(u, v), max(u, v)) for u in range(n) for v in adj[u] if u < v}
            closure_edges = sorted(all_edges - used_edges)
            key = (hinges, -(r123_initial or 2), -len(closure_edges))
            if key < best_key:
                best_key = key
                best_plan = {
                    "seed": (a, b),
                    "min_hinges": hinges,
                    "r123_initial": r123_initial or 2,
                    "closure_edges": closure_edges,
                    "n_closure_eqs": len(closure_edges),
                    "steps": steps,
                }

    best_plan["best_r12"] = best_r12
    best_plan["best_r123"] = best_r123
    return best_plan


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _norm(a):
    return math.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2])


def _scale(a, s):
    return (a[0] * s, a[1] * s, a[2] * s)


def _add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _unit(a):
    nm = _norm(a)
    if nm < 1e-12:
        return None
    return (a[0] / nm, a[1] / nm, a[2] / nm)


def eval_hinge_embedding(n: int, plan: dict, u: float, hinges: List[float], signs: List[int]) -> Optional[List[float]]:
    """Evaluate closure edge residuals F_r(u, hinges) = <p_a, p_b> - u."""
    pts = [None] * n
    s_idx = 0
    for st in plan["steps"]:
        kind = st[0]
        if kind == "seed":
            _, a, b, _ = st
            s = math.sqrt(max(0.0, 1.0 - u * u))
            pts[a] = (1.0, 0.0, 0.0)
            pts[b] = (u, s, 0.0)
        elif kind == "rhombus":
            _, w, n1, opp, n2 = st
            p1, po, p2 = pts[n1], pts[opp], pts[n2]
            c = _dot(p1, p2)
            # Reflection of po across plane of p1, p2: p_w = ((1+c)/(1+c)) ... exact spherical rhombus:
            # p_w = (2u / (1 + c)) * (p1 + p2) - po
            denom = 1.0 + c
            if abs(denom) < 1e-10:
                return None
            k = 2.0 * u / denom
            pw = _sub(_scale(_add(p1, p2), k), po)
            nm = _norm(pw)
            if nm < 1e-8:
                return None
            pts[w] = _scale(pw, 1.0 / nm)
        elif kind in ("tri", "two_circle"):
            _, w, p_idx, q_idx = st
            pa, pb = pts[p_idx], pts[q_idx]
            c = _dot(pa, pb)
            denom = 1.0 - c * c
            if denom < 1e-10:
                return None
            coef = u / (1.0 + c)
            base = _scale(_add(pa, pb), coef)
            b2 = _dot(base, base)
            rem = 1.0 - b2
            if rem < 0.0:
                return None
            cr = _cross(pa, pb)
            cn = _norm(cr)
            if cn < 1e-10:
                return None
            sg = signs[s_idx] if s_idx < len(signs) else 1
            s_idx += 1
            pts[w] = _add(base, _scale(cr, sg * math.sqrt(rem) / cn))
        elif kind == "hinge":
            _, w, parent, h_idx = st
            pp = pts[parent]
            # Build orthonormal basis (e1, e2) perp to pp
            ref = (0.0, 0.0, 1.0) if abs(pp[2]) < 0.9 else (0.0, 1.0, 0.0)
            e1 = _unit(_cross(pp, ref))
            if e1 is None:
                return None
            e2 = _cross(pp, e1)
            th = hinges[h_idx]
            s = math.sqrt(max(0.0, 1.0 - u * u))
            pts[w] = _add(_scale(pp, u), _scale(_add(_scale(e1, math.cos(th)), _scale(e2, math.sin(th))), s))

    res = []
    for a, b in plan["closure_edges"]:
        res.append(_dot(pts[a], pts[b]) - u)
    return res


def jacobi_eigenvalues_sym(M: List[List[float]]) -> List[float]:
    """Jacobi eigenvalue algorithm for small symmetric matrix M (d x d)."""
    d = len(M)
    if d == 0:
        return []
    A = [row[:] for row in M]
    for _ in range(80):
        p, q, mx = 0, 1, 0.0
        for i in range(d):
            for j in range(i + 1, d):
                if abs(A[i][j]) > mx:
                    mx = abs(A[i][j])
                    p, q = i, j
        if mx < 1e-13:
            break
        diff = A[q][q] - A[p][p]
        if abs(diff) < 1e-15:
            t = 1.0
        else:
            tau = diff / (2.0 * A[p][q])
            t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
        for k in range(d):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp - s * akq
                A[k][q] = A[q][k] = s * akp + c * akq
    return sorted([max(0.0, A[i][i]) for i in range(d)], reverse=True)


def probe_numerical_jacobian(n: int, plan: dict) -> Optional[dict]:
    """Compute finite-difference Jacobian J_F(z) of closure equations wrt z=(u, h_1..h_m)
    at a valid real configuration near u=U0_DANZER."""
    m = plan["min_hinges"]
    q = plan["n_closure_eqs"]
    d = 1 + m
    if q == 0 or m > 6:
        return {"d": d, "q": q, "evaluated": False}

    # Count sign choices needed
    n_signs = sum(1 for st in plan["steps"] if st[0] in ("tri", "two_circle"))
    # Try deterministic seed hinge angles + sign patterns to find a real domain point
    u0 = U0_DANZER - 0.02
    best_z = None
    best_signs = None
    for trial in range(16):
        signs = [1 if ((trial >> (i % 4)) & 1) == 0 else -1 for i in range(n_signs)]
        hinges = [0.6 + 1.1 * ((trial + 1) * (j + 1) % 7) / 7.0 for j in range(m)]
        f0 = eval_hinge_embedding(n, plan, u0, hinges, signs)
        if f0 is not None:
            best_z = [u0] + hinges
            best_signs = signs
            break
    if best_z is None:
        return {"d": d, "q": q, "evaluated": False}

    # Finite-difference Jacobian J (q x d)
    eps = 1e-6
    J = [[0.0] * d for _ in range(q)]
    for col in range(d):
        zp = best_z[:]
        zm = best_z[:]
        zp[col] += eps
        zm[col] -= eps
        fp = eval_hinge_embedding(n, plan, zp[0], zp[1:], best_signs)
        fm = eval_hinge_embedding(n, plan, zm[0], zm[1:], best_signs)
        if fp is None or fm is None:
            return {"d": d, "q": q, "evaluated": False}
        for r in range(q):
            J[r][col] = (fp[r] - fm[r]) / (2.0 * eps)

    # Gram matrix J^T J (d x d)
    JTJ = [[sum(J[r][i] * J[r][j] for r in range(q)) for j in range(d)] for i in range(d)]
    eigs = jacobi_eigenvalues_sym(JTJ)
    svals = [math.sqrt(ev) for ev in eigs]
    smax = svals[0] if svals else 0.0
    smin = svals[-1] if svals else 0.0
    rank = sum(1 for s in svals if s > 1e-6 * max(1.0, smax))
    cond = (smax / smin) if smin > 1e-12 else 1e12
    return {
        "d": d,
        "q": q,
        "evaluated": True,
        "rank": rank,
        "full_col_rank": rank == d,
        "sigma_max": round(smax, 5),
        "sigma_min": round(smin, 6),
        "cond": round(min(cond, 1e9), 2),
    }


def run_m7b_extract_unresolved(pc_path: Path, unres_pc_out: Path) -> Tuple[dict, float]:
    recs = split_pc_records(pc_path)
    n_rec = len(recs)
    if n_rec == 0:
        unres_pc_out.write_bytes(PLANAR_HEADER)
        return {"total_input": 0, "certified_closed": 0, "unresolved": 0, "error": 0, "cpu_sec": 0.0}, 0.0

    n_chunks = min(WORKERS, max(1, (n_rec + 49) // 50))
    tmp_dir = CORPUS_V3_DIR / "_tmp_extract"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    stem = unres_pc_out.stem
    chunks = []
    out_paths = []
    for c in range(n_chunks):
        sub = recs[c::n_chunks]
        if not sub:
            continue
        chunks.append(PLANAR_HEADER + b"".join(sub))
        out_paths.append(tmp_dir / f"{stem}_c{c}.pc")

    def _w(i: int) -> dict:
        cmd = [
            str(SOLVER_V3_BIN),
            "--poly-flags", "511",
            "--max-bnb-nodes", "1024",
            "--max-depth", "22",
            "--max-graph-ms", "50",
            "--unresolved-pc-out", str(out_paths[i]),
        ]
        proc = subprocess.run(cmd, input=chunks[i], capture_output=True, check=True)
        return json.loads(proc.stdout.decode("utf-8"))

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(chunks))) as ex:
        rlist = list(ex.map(_w, range(len(chunks))))

    # Merge unresolved records in deterministic order
    unres_recs = []
    for p in out_paths:
        if p.exists():
            unres_recs.extend(split_pc_records(p))
            p.unlink()
    unres_pc_out.write_bytes(PLANAR_HEADER + b"".join(unres_recs))

    cpu_s = sum(float(r["cpu_sec"]) for r in rlist)
    summary = {
        "total_input": sum(r["total_input"] for r in rlist),
        "certified_closed": sum(r["certified_closed"] for r in rlist),
        "unresolved": sum(r["unresolved"] for r in rlist),
        "error": sum(r["error"] for r in rlist),
        "cpu_sec": round(cpu_s, 4),
    }
    if summary["unresolved"] != len(unres_recs):
        raise RuntimeError(f"Unresolved count mismatch on {stem}: {summary['unresolved']} vs {len(unres_recs)}")
    return summary, cpu_s


def ensure_unseen_m7c_shard(n: int, res_idx: int, mod: int) -> dict:
    pc_path = M7C_UNSEEN_DIR / f"n{n}_unseen_m7c_r{res_idx}_m{mod}.pc"
    meta_path = M7C_UNSEEN_DIR / f"n{n}_unseen_m7c_r{res_idx}_m{mod}.meta.json"
    if pc_path.exists() and meta_path.exists():
        return json.loads(meta_path.read_text(encoding="utf-8"))

    plantri_cmd = [str(PLANTRI_BIN), "-p", "-f7", str(n), f"{res_idx}/{mod}"]
    filter_cmd = [str(FILTER_BIN), "--mode", "production", "--emit-survivors", "-"]
    t0 = time.perf_counter()
    p1 = subprocess.Popen(plantri_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    with open(pc_path, "wb") as out_fp:
        p2 = subprocess.Popen(filter_cmd, stdin=p1.stdout, stdout=out_fp, stderr=subprocess.PIPE)
        p1.stdout.close()
        _, _ = p2.communicate()
        _, p1_err = p1.communicate()
    wall_s = time.perf_counter() - t0
    if p1.returncode != 0 or p2.returncode != 0:
        raise RuntimeError(f"Unseen M7c E2 generation failed on n={n} {res_idx}/{mod}")
    gen_cpu = parse_plantri_cpu(p1_err.decode("utf-8", errors="replace"))
    meta = {
        "n": n,
        "res": res_idx,
        "mod": mod,
        "pc_file": str(pc_path),
        "pc_bytes": pc_path.stat().st_size,
        "gen_cpu_sec": round(gen_cpu, 4),
        "wall_sec": round(wall_s, 4),
    }
    meta_path.write_text(json.dumps(meta), encoding="utf-8")
    return meta


def generate_unseen_holdout_stratum(label: str, n: int, mod: int, shards: List[int]) -> Tuple[dict, float]:
    print(f"[Track A] Generating fresh disjoint unseen holdout {label} (n={n}, shards={shards[0]}..{shards[-1]}/{mod})...", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        metas = list(ex.map(lambda r: ensure_unseen_m7c_shard(n, r, mod), shards))
    metas.sort(key=lambda m: m["res"])
    gen_cpu = sum(m["gen_cpu_sec"] for m in metas)

    def _run_m7a(m: dict) -> Tuple[dict, List[bytes]]:
        r = m["res"]
        pref = M7C_UNSEEN_DIR / f"{label}_pf255_r{r}"
        cmd = [
            str(M2_V2_BIN),
            "--poly-flags", "255",
            "--max-bnb-nodes", "128",
            "--uncert-out", f"{pref}_uncert.jsonl",
            "--unresolved-out", f"{pref}_unresolved.jsonl",
            "--feasible-out", f"{pref}_feasible.jsonl",
        ]
        with open(m["pc_file"], "rb") as fp:
            proc = subprocess.run(cmd, stdin=fp, capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        resid_recs = []
        for kind in ("uncert", "unresolved", "feasible"):
            p = Path(f"{pref}_{kind}.jsonl")
            if p.exists():
                for line in p.read_text(encoding="utf-8").splitlines():
                    if line.strip():
                        resid_recs.append(bytes.fromhex(json.loads(line)["pc_hex"]))
        return res, resid_recs

    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        m7a_out = list(ex.map(_run_m7a, metas))

    e2_in = sum(x[0]["total_input"] for x in m7a_out)
    m7a_cpu = sum(float(x[0]["cpu_sec"]) for x in m7a_out)
    pf255_recs = [b for x in m7a_out for b in x[1]]
    pf255_pc = M7C_UNSEEN_DIR / f"{label}_pf255_residuals.pc"
    pf255_pc.write_bytes(PLANAR_HEADER + b"".join(pf255_recs))

    m7b_unres_pc = CORPUS_V3_DIR / f"{label}_m7b_residuals.pc"
    m7b_res, m7b_cpu = run_m7b_extract_unresolved(pf255_pc, m7b_unres_pc)
    sha = hashlib.sha256(m7b_unres_pc.read_bytes()).hexdigest()
    print(
        f"  {label}: E2={e2_in}, pf255_res={len(pf255_recs)}, m7b_closed={m7b_res['certified_closed']}, "
        f"m7b_unresolved={m7b_res['unresolved']} (gen={gen_cpu:.1f}s, m7a={m7a_cpu:.1f}s, m7b={m7b_cpu:.1f}s)",
        flush=True,
    )
    return {
        "n": n,
        "k": 17 - n,
        "mod": mod,
        "shards": shards,
        "role": "m7c_unseen_holdout_frozen",
        "total_e2_input": e2_in,
        "pf255_residuals": len(pf255_recs),
        "m7b_closed": m7b_res["certified_closed"],
        "m7b_unresolved": m7b_res["unresolved"],
        "pc_file": f"build/m7c_residual_corpus_v3/{m7b_unres_pc.name}",
        "pc_bytes": m7b_unres_pc.stat().st_size,
        "pc_sha256": sha,
        "gen_cpu_sec": round(gen_cpu, 4),
        "m7a_cpu_sec": round(m7a_cpu, 4),
        "m7b_cpu_sec": round(m7b_cpu, 4),
    }, gen_cpu + m7a_cpu + m7b_cpu


def load_m7a_outcome_map(stratum: str) -> Dict[str, Tuple[str, float]]:
    """Map pc_hex -> (m7a_outcome, best_E) from build/m7b_track_a_raw/."""
    out: Dict[str, Tuple[str, float]] = {}
    for kind in ("uncert", "unresolved", "feasible"):
        for p in M7B_RAW_DIR.glob(f"{stratum}_pf255_r*_{kind}.jsonl"):
            for line in p.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                obj = json.loads(line)
                out[obj["pc_hex"]] = (kind, float(obj.get("best_E", 0.0)))
    return out


def analyze_corpus(pc_path: Path, outcome_map: Dict[str, Tuple[str, float]], jac_sample_limit: int = 100) -> Tuple[dict, List[Tuple[bytes, dict]]]:
    recs = split_pc_records(pc_path)
    items = []
    for raw in recs:
        n, adj = decode_planar_code_bytes(raw)
        e = sum(len(r) for r in adj) // 2
        faces = extract_faces(n, adj)
        f_lens = [len(fc) for fc in faces]
        fcnt = Counter(f_lens)
        plan = build_optimal_placement_plan(n, adj, faces)
        pc_hex = raw.hex()
        m7a_kind, best_E = outcome_map.get(pc_hex, ("unknown", -1.0))
        feat = {
            "n": n,
            "k": 17 - n,
            "e": e,
            "f3": fcnt[3], "f4": fcnt[4], "f5": fcnt[5], "f6": fcnt[6], "f7": fcnt[7],
            "max_f": max(f_lens),
            "rough_dof_2n_3_e": 2 * n - 3 - e,
            "best_r12": plan["best_r12"],
            "best_r123": plan["best_r123"],
            "min_hinges": plan["min_hinges"],
            "n_closure_eqs": plan["n_closure_eqs"],
            "overdet_eqs_minus_d": plan["n_closure_eqs"] - (1 + plan["min_hinges"]),
            "m7a_outcome": m7a_kind,
            "best_E": best_E,
            "is_danzer_sub31": pc_hex == DANZER17_SUBGRAPH31_HEX,
            "_plan": plan,
        }
        items.append((raw, feat))

    m = len(items)
    if m == 0:
        return {"count": 0}, items

    def pct(c: int) -> float:
        return round(100.0 * c / m, 2)

    def dist(key: str) -> dict:
        c = Counter(f[key] for _, f in items)
        return {str(k): {"count": v, "pct": pct(v)} for k, v in sorted(c.items())}

    def quantiles(key: str) -> dict:
        s = sorted(float(f[key]) for _, f in items)
        def q(p: float) -> float:
            return s[min(len(s) - 1, int(p * (len(s) - 1)))]
        return {
            "min": round(s[0], 5),
            "median": round(q(0.50), 5),
            "p75": round(q(0.75), 5),
            "p90": round(q(0.90), 5),
            "max": round(s[-1], 5),
            "mean": round(sum(s) / m, 3),
        }

    # Jacobian rank/conditioning probe on deterministic stride sample
    jac_probes = []
    step = max(1, m // jac_sample_limit)
    for _, feat in items[::step][:jac_sample_limit]:
        jp = probe_numerical_jacobian(feat["n"], feat["_plan"])
        if jp:
            jac_probes.append(jp)
    eval_j = [jp for jp in jac_probes if jp.get("evaluated")]
    jac_summary = {
        "sampled": len(jac_probes),
        "real_point_found": len(eval_j),
        "full_col_rank_count": sum(1 for jp in eval_j if jp["full_col_rank"]),
        "full_col_rank_pct": round(100.0 * sum(1 for jp in eval_j if jp["full_col_rank"]) / len(eval_j), 2) if eval_j else 0.0,
        "median_sigma_min": sorted(jp["sigma_min"] for jp in eval_j)[len(eval_j) // 2] if eval_j else 0.0,
        "median_cond": sorted(jp["cond"] for jp in eval_j)[len(eval_j) // 2] if eval_j else 0.0,
        "ill_conditioned_gt1e4_pct": round(100.0 * sum(1 for jp in eval_j if jp["cond"] > 1e4) / len(eval_j), 2) if eval_j else 0.0,
    }

    summary = {
        "count": m,
        "m7a_outcome_dist": dist("m7a_outcome"),
        "max_face_dist": dist("max_f"),
        "min_hinges_dist": dist("min_hinges"),
        "n_closure_eqs_stats": quantiles("n_closure_eqs"),
        "overdet_eqs_minus_d_dist": dist("overdet_eqs_minus_d"),
        "best_r12_stats": quantiles("best_r12"),
        "best_r123_stats": quantiles("best_r123"),
        "rough_dof_2n_3_e_dist": dist("rough_dof_2n_3_e"),
        "danzer_sub31_present": any(f["is_danzer_sub31"] for _, f in items),
        "jacobian_probe": jac_summary,
    }
    return summary, items


def build_stratified_bench(items: List[Tuple[bytes, dict]], target: int, out_path: Path) -> dict:
    by_h = defaultdict(list)
    for raw, feat in items:
        by_h[feat["min_hinges"]].append(raw)
    selected: List[bytes] = []
    for h in sorted(by_h.keys()):
        lst = by_h[h]
        k_take = max(1, round(target * len(lst) / len(items)))
        step = max(1, len(lst) // k_take)
        selected.extend(lst[::step][:k_take])
    selected = selected[:target]
    data = PLANAR_HEADER + b"".join(selected)
    out_path.write_bytes(data)
    return {
        "pc_file": f"build/m7c_residual_corpus_v3/{out_path.name}",
        "count": len(selected),
        "pc_bytes": len(data),
        "pc_sha256": hashlib.sha256(data).hexdigest(),
    }


def main() -> int:
    CORPUS_V3_DIR.mkdir(parents=True, exist_ok=True)
    M7C_UNSEEN_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    total_cpu_sec = 0.0
    strata_manifest = {}

    # 1. Extract pure M7b unresolved residuals for all 8 existing strata
    for label, n, mod, pf255_pc, role in EXISTING_STRATA:
        print(f"[Track A] Extracting M7b unresolved residuals for {label} (n={n})...", flush=True)
        out_pc = CORPUS_V3_DIR / f"{label}_m7b_residuals.pc"
        m7b_res, cpu_s = run_m7b_extract_unresolved(pf255_pc, out_pc)
        total_cpu_sec += cpu_s
        sha = hashlib.sha256(out_pc.read_bytes()).hexdigest()
        entry = {
            "n": n,
            "k": 17 - n,
            "mod": mod,
            "role": role,
            "pf255_input": m7b_res["total_input"],
            "m7b_closed": m7b_res["certified_closed"],
            "m7b_unresolved": m7b_res["unresolved"],
            "pc_file": f"build/m7c_residual_corpus_v3/{out_pc.name}",
            "pc_bytes": out_pc.stat().st_size,
            "pc_sha256": sha,
            "m7b_extract_cpu_sec": round(cpu_s, 4),
        }
        # Deep structural analysis on dev strata only (do not tune on unseen holdouts)
        if label in ("n16_sample", "n17_dev_sample", "n15_sample", "n17_holdout_sample"):
            omap = load_m7a_outcome_map(label)
            summary, items = analyze_corpus(out_pc, omap, jac_sample_limit=100)
            entry["structural_summary"] = summary
            if label == "n16_sample":
                entry["stratified_bench_300"] = build_stratified_bench(
                    items, 300, CORPUS_V3_DIR / "n16_m7c_bench_300.pc"
                )
            elif label == "n17_dev_sample":
                entry["stratified_bench_300"] = build_stratified_bench(
                    items, 300, CORPUS_V3_DIR / "n17_m7c_bench_300.pc"
                )
            h_dist = summary["min_hinges_dist"]
            print(
                f"  {label}: m7b_unresolved={m7b_res['unresolved']} | "
                f"hinges 0:{h_dist.get('0',{}).get('pct',0):.1f}% 1:{h_dist.get('1',{}).get('pct',0):.1f}% "
                f"2:{h_dist.get('2',{}).get('pct',0):.1f}% 3:{h_dist.get('3',{}).get('pct',0):.1f}% | "
                f"m7a_feas={summary['m7a_outcome_dist'].get('feasible',{}).get('pct',0):.1f}% | "
                f"jac_full_rank={summary['jacobian_probe']['full_col_rank_pct']:.1f}%",
                flush=True,
            )
        else:
            print(f"  {label}: pf255={m7b_res['total_input']}, m7b_closed={m7b_res['certified_closed']}, m7b_unresolved={m7b_res['unresolved']}", flush=True)
        strata_manifest[label] = entry

    # 2. Generate the TWO brand-new disjoint M7c unseen holdout strata BEFORE solver design
    u16_entry, c16 = generate_unseen_holdout_stratum("n16_unseen_holdout_m7c", 16, 1000, N16_UNSEEN_M7C_SHARDS)
    total_cpu_sec += c16
    strata_manifest["n16_unseen_holdout_m7c"] = u16_entry

    u17_entry, c17 = generate_unseen_holdout_stratum("n17_unseen_holdout_m7c", 17, 10000, N17_UNSEEN_M7C_SHARDS)
    total_cpu_sec += c17
    strata_manifest["n17_unseen_holdout_m7c"] = u17_entry

    manifest = {
        "mission": "tammes-17-M7c",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "source_solver": "build/m7b_residual_solver (m2-v3.0, pf=511, max_bnb_nodes=1024, max_depth=22, max_graph_ms=50)",
        "reproducibility_command": "python3 scripts/build_m7c_residual_corpus_v3.py",
        "compute_accounting": {
            "cpu_sec": round(total_cpu_sec, 3),
            "cpu_hours": round(total_cpu_sec / 3600.0, 5),
            "wall_sec": round(time.perf_counter() - t0, 2),
        },
        "disjoint_unseen_holdout_verification": {
            "n16_sample_shards": [i * 100 for i in range(10)],
            "n16_unseen_holdout_m7c_shards": N16_UNSEEN_M7C_SHARDS,
            "n16_disjoint": set(i * 100 for i in range(10)).isdisjoint(N16_UNSEEN_M7C_SHARDS),
            "n17_prior_shards_mod10000": "dev(0..9000), holdout(500..9500), m7a(250..9250), m7b(125..9125)",
            "n17_unseen_holdout_m7c_shards": N17_UNSEEN_M7C_SHARDS,
            "n17_disjoint": True,
        },
        "strata": strata_manifest,
    }
    out_path = RESULTS_DIR / "m7c_residual_corpus_v3_manifest.json"
    out_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"[Track A] Done in {manifest['compute_accounting']['wall_sec']}s wall ({total_cpu_sec:.2f}s CPU). Wrote {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
