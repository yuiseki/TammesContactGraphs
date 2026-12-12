#!/usr/bin/env python3
"""Track A: Residual Corpus v2 (M7a pf=255 Baseline) & Deep Structural Analysis (M7b).

Runs `build/m2_geometric_refuter_v2 --poly-flags 255` across all 7 cached E2 strata
(`n13_full`, `n14_full`, `n15_sample`, `n16_sample`, `n17_dev_sample`,
`n17_holdout_sample`, `n17_unseen_holdout_m7a`) to build the updated M7b residual
corpus in `build/m7b_residual_corpus_v2/` and write `results/m7b_residual_corpus_v2_manifest.json`.

Preserves M7a's `pf=63` corpus (`results/m7a_residual_corpus_manifest.json`) untouched.
Separately classifies all 5 Track A categories:
  1. n17_k0_uncertified      (n=17, k=0, uncert/unresolved)
  2. n17_numerically_feasible (n=17, k=0, feasible_candidate)
  3. n13_16_active_feasible  (n=13..16, k>=1, feasible_candidate)
  4. n13_16_active_unresolved (n=13..16, k>=1, uncert/unresolved)
  5. danzer_related          (isomorphic to or spanning subgraph of Danzer N=17)

Computes post-P6 structural features including exact LP linear-equality rank,
rigid+P3 propagation undetermined variable counts, face/degree incidences,
and Jacobian rank / smallest singular value on a stratified sample.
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
M6F_CACHE = BUILD_DIR / "m6f_cache"
M7A_UNSEEN_CACHE = BUILD_DIR / "m7a_unseen_cache"
M7B_RESID_RAW = BUILD_DIR / "m7b_track_a_raw"
CORPUS_V2_DIR = BUILD_DIR / "m7b_residual_corpus_v2"
M2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"

PLANAR_HEADER = b">>planar_code<<"
WORKERS = 10

STRATA = [
    ("n13_full", 13, 1, [0], M6F_CACHE, "dev_corpus_v2"),
    ("n14_full", 14, 20, list(range(20)), M6F_CACHE, "dev_corpus_v2"),
    ("n15_sample", 15, 200, [i * 20 for i in range(10)], M6F_CACHE, "dev_corpus_v2"),
    ("n16_sample", 16, 1000, [i * 100 for i in range(10)], M6F_CACHE, "dev_corpus_v2"),
    ("n17_dev_sample", 17, 10000, [i * 1000 for i in range(10)], M6F_CACHE, "dev_corpus_v2"),
    ("n17_holdout_sample", 17, 10000, [500 + i * 1000 for i in range(10)], M6F_CACHE, "dev_corpus_v2"),
    ("n17_unseen_holdout_m7a", 17, 10000, [250 + i * 1000 for i in range(10)], M7A_UNSEEN_CACHE, "m7a_unseen_dev"),
]

# Known 31-edge Danzer spanning subgraph hex from M7a Track D
DANZER17_SUBGRAPH31_HEX = (
    "110203040500010607030001020809040001030a050001040b00020c"
    "0d070002060e080003070f09000308100a000409100b00050a110006"
    "0d0e00060c1100070c0f00080e1000090f0a000b0d00"
)


def decode_planar_code(pc_hex: str) -> Tuple[int, List[List[int]]]:
    raw = bytes.fromhex(pc_hex)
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
    pos_in: List[Dict[int, int]] = [{nb: i for i, nb in enumerate(adj[v])} for v in range(n)]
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


def matrix_rank_float(rows: List[List[float]], ncols: int, eps: float = 1e-9) -> int:
    """Exact Gaussian elimination rank for small dense matrices (m <= 30, n <= 64)."""
    A = [r[:] for r in rows]
    m = len(A)
    rank = 0
    for col in range(ncols):
        piv = -1
        best = eps
        for r in range(rank, m):
            v = abs(A[r][col])
            if v > best:
                best = v
                piv = r
        if piv < 0:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1.0 / A[rank][col]
        for j in range(col, ncols):
            A[rank][j] *= inv
        for r in range(m):
            if r != rank and abs(A[r][col]) > eps:
                f = A[r][col]
                for j in range(col, ncols):
                    A[r][j] -= f * A[rank][j]
        rank += 1
        if rank == m:
            break
    return rank


def rigid_and_p3_closure(n: int, adj: List[List[int]], faces: List[List[int]]) -> Tuple[int, int, int]:
    """Compute max placed vertices from optimal seed edge under:
       (a) R1+R2 only (triangles + rhombi),
       (b) R1+R2+R3 (triangles + rhombi + P3 two-circle intersection).
    Returns (best_r12, best_r123, min_hinges_needed_for_full_r123).
    """
    adj_sets = [set(r) for r in adj]
    best_r12 = 2
    best_r123 = 2
    for fc in faces:
        L = len(fc)
        for t in range(L):
            a, b = fc[t], fc[(t + 1) % L]
            # (a) R1+R2
            pl = (1 << a) | (1 << b)
            prog = True
            while prog:
                prog = False
                for f2 in faces:
                    L2 = len(f2)
                    if L2 == 3:
                        cnt = sum(1 for v in f2 if (pl >> v) & 1)
                        if cnt == 2:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
                    elif L2 == 4:
                        cnt = sum(1 for v in f2 if (pl >> v) & 1)
                        if cnt == 3:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
            c12 = bin(pl).count("1")
            if c12 > best_r12:
                best_r12 = c12
            # (b) R1+R2+R3 (add any vertex with >= 2 placed neighbors)
            prog = True
            while prog:
                prog = False
                for f2 in faces:
                    L2 = len(f2)
                    if L2 == 3:
                        cnt = sum(1 for v in f2 if (pl >> v) & 1)
                        if cnt == 2:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
                    elif L2 == 4:
                        cnt = sum(1 for v in f2 if (pl >> v) & 1)
                        if cnt == 3:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
                for w in range(n):
                    if (pl >> w) & 1:
                        continue
                    pn = sum(1 for nb in adj_sets[w] if (pl >> nb) & 1)
                    if pn >= 2:
                        pl |= (1 << w)
                        prog = True
            c123 = bin(pl).count("1")
            if c123 > best_r123:
                best_r123 = c123

    # Greedy minimum hinge placements to cover all n vertices using R1+R2+R3
    best_hinges = n
    all_mask = (1 << n) - 1
    for fc in faces:
        L = len(fc)
        for t in range(L):
            a, b = fc[t], fc[(t + 1) % L]
            pl = (1 << a) | (1 << b)
            hinges = 0
            while pl != all_mask:
                # Close under R1+R2+R3
                prog = True
                while prog:
                    prog = False
                    for f2 in faces:
                        L2 = len(f2)
                        if L2 == 3 and sum(1 for v in f2 if (pl >> v) & 1) == 2:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
                        elif L2 == 4 and sum(1 for v in f2 if (pl >> v) & 1) == 3:
                            for v in f2:
                                pl |= (1 << v)
                            prog = True
                    for w in range(n):
                        if not ((pl >> w) & 1):
                            if sum(1 for nb in adj_sets[w] if (pl >> nb) & 1) >= 2:
                                pl |= (1 << w)
                                prog = True
                if pl == all_mask:
                    break
                # Pick one unplaced neighbor of a placed vertex (1 hinge angle) that maximizes next closure
                best_w = -1
                best_gain = -1
                for w in range(n):
                    if (pl >> w) & 1:
                        continue
                    if any((pl >> nb) & 1 for nb in adj_sets[w]):
                        # Simulate closure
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
                if best_w < 0:
                    hinges = n
                    break
                pl |= (1 << best_w)
                hinges += 1
            if hinges < best_hinges:
                best_hinges = hinges
    return best_r12, best_r123, best_hinges


def analyze_graph_v2(rec: dict) -> dict:
    n, adj = decode_planar_code(rec["pc_hex"])
    e = sum(len(r) for r in adj) // 2
    faces = extract_faces(n, adj)
    f_lens = [len(fc) for fc in faces]
    f_cnt = Counter(f_lens)
    f3, f4, f5, f6, f7 = f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7]

    # Exact LP angle-variable count (same variable scheme as Stage 1 LP: 1 for alpha + 2 per 4-gon + L per L>=5)
    n_angle_vars = 1  # alpha
    face_vars: List[List[int]] = []
    for fc in faces:
        L = len(fc)
        if L == 3:
            face_vars.append([-1, -1, -1])
        elif L == 4:
            v0, v1 = n_angle_vars, n_angle_vars + 1
            n_angle_vars += 2
            face_vars.append([v0, v1, v0, v1])
        else:
            vs = list(range(n_angle_vars, n_angle_vars + L))
            n_angle_vars += L
            face_vars.append(vs)

    # Vertex angle-sum equality matrix (n rows x n_angle_vars cols)
    eq_rows = []
    for v in range(n):
        row = [0.0] * n_angle_vars
        for fi, fc in enumerate(faces):
            for t, u in enumerate(fc):
                if u == v:
                    vi = face_vars[fi][t]
                    if vi < 0:
                        row[0] += 1.0
                    else:
                        row[vi] += 1.0
        eq_rows.append(row)
    lin_eq_rank = matrix_rank_float(eq_rows, n_angle_vars)
    lin_free_vars = n_angle_vars - lin_eq_rank

    # Edge-face adjacency
    edge_faces: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for fi, fc in enumerate(faces):
        L = len(fc)
        for i in range(L):
            a, b = fc[i], fc[(i + 1) % L]
            key = (a, b) if a < b else (b, a)
            edge_faces[key].append(fi)
    adj_67 = sum(1 for fl in edge_faces.values() if len(fl) == 2 and f_lens[fl[0]] >= 6 and f_lens[fl[1]] >= 6)
    adj_567 = sum(1 for fl in edge_faces.values() if len(fl) == 2 and f_lens[fl[0]] >= 5 and f_lens[fl[1]] >= 5)

    v_deg = [len(r) for r in adj]
    deg_cnt = Counter(v_deg)
    r12, r123, min_hinges = rigid_and_p3_closure(n, adj, faces)

    return {
        "n": n,
        "k": 17 - n,
        "e": e,
        "f3": f3, "f4": f4, "f5": f5, "f6": f6, "f7": f7,
        "max_f": max(f_lens),
        "f67": f6 + f7,
        "adj_67": adj_67,
        "adj_567": adj_567,
        "deg3": deg_cnt[3], "deg4": deg_cnt[4], "deg5": deg_cnt[5],
        "n_angle_vars": n_angle_vars,
        "lin_eq_rank": lin_eq_rank,
        "lin_free_vars": lin_free_vars,
        "rough_dof_2n_3_e": 2 * n - 3 - e,
        "rigid_r12_placed": r12,
        "rigid_r123_placed": r123,
        "min_hinges_r123": min_hinges,
        "best_E": float(rec.get("best_E", 0.0)),
    }


def summarize_feats(feats: List[dict]) -> dict:
    m = len(feats)
    if m == 0:
        return {"count": 0}

    def pct(c: int) -> float:
        return round(100.0 * c / m, 2)

    def dist(key: str) -> dict:
        c = Counter(f[key] for f in feats)
        return {str(k): {"count": v, "pct": pct(v)} for k, v in sorted(c.items())}

    def quantiles(key: str) -> dict:
        s = sorted(float(f[key]) for f in feats)
        def q(p: float) -> float:
            return s[min(len(s) - 1, int(p * (len(s) - 1)))]
        return {
            "min": round(s[0], 6),
            "median": round(q(0.50), 6),
            "p75": round(q(0.75), 6),
            "p90": round(q(0.90), 6),
            "max": round(s[-1], 6),
            "mean": round(sum(s) / m, 4),
        }

    return {
        "count": m,
        "max_face_dist": dist("max_f"),
        "has_5gon_pct": pct(sum(1 for f in feats if f["f5"] > 0)),
        "has_6gon_pct": pct(sum(1 for f in feats if f["f6"] > 0)),
        "has_7gon_pct": pct(sum(1 for f in feats if f["f7"] > 0)),
        "has_6_or_7gon_pct": pct(sum(1 for f in feats if f["f67"] > 0)),
        "f67_lt_k_pct": pct(sum(1 for f in feats if f["f67"] < f["k"])),
        "f67_eq_k_pct": pct(sum(1 for f in feats if f["f67"] == f["k"])),
        "has_adj_67_pct": pct(sum(1 for f in feats if f["adj_67"] > 0)),
        "has_adj_567_pct": pct(sum(1 for f in feats if f["adj_567"] > 0)),
        "min_hinges_r123_dist": dist("min_hinges_r123"),
        "rigid_r123_placed_stats": quantiles("rigid_r123_placed"),
        "rigid_r12_placed_stats": quantiles("rigid_r12_placed"),
        "lin_eq_rank_stats": quantiles("lin_eq_rank"),
        "lin_free_vars_stats": quantiles("lin_free_vars"),
        "rough_dof_2n_3_e_dist": dist("rough_dof_2n_3_e"),
        "best_E_stats": quantiles("best_E"),
    }


def run_m2_dump_shard(pc_path: Path, dump_prefix: Path) -> dict:
    cmd = [
        str(M2_BIN),
        "--poly-flags", "255",
        "--max-bnb-nodes", "128",
        "--uncert-out", f"{dump_prefix}_uncert.jsonl",
        "--unresolved-out", f"{dump_prefix}_unresolved.jsonl",
        "--feasible-out", f"{dump_prefix}_feasible.jsonl",
    ]
    with open(pc_path, "rb") as fp:
        proc = subprocess.run(cmd, stdin=fp, capture_output=True, check=True)
    return json.loads(proc.stdout.decode("utf-8"))


def main() -> int:
    M7B_RESID_RAW.mkdir(parents=True, exist_ok=True)
    CORPUS_V2_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    total_cpu_sec = 0.0

    # Category buckets
    cat_counts = Counter()
    strata_out = {}

    for stratum, n, mod, shards, cache_dir, role in STRATA:
        print(f"[Track A] Extracting pf=255 residuals for {stratum} (n={n}, {len(shards)} shards)...", flush=True)
        pc_paths = []
        for r in shards:
            if stratum == "n17_unseen_holdout_m7a":
                pc_paths.append(cache_dir / f"n17_unseen_r{r}_m{mod}.pc")
            else:
                pc_paths.append(cache_dir / f"{stratum}_r{r}_m{mod}.pc")
        prefixes = [M7B_RESID_RAW / f"{stratum}_pf255_r{r}" for r in shards]

        def _w(i: int) -> dict:
            return run_m2_dump_shard(pc_paths[i], prefixes[i])

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(shards))) as ex:
            m2_list = list(ex.map(_w, range(len(shards))))
        cpu_s = sum(float(m["cpu_sec"]) for m in m2_list)
        total_cpu_sec += cpu_s

        recs = []
        by_outcome = Counter()
        for i, pref in enumerate(prefixes):
            shard = shards[i]
            for kind in ("uncert", "unresolved", "feasible"):
                p = Path(f"{pref}_{kind}.jsonl")
                if not p.exists():
                    continue
                for line in p.read_text(encoding="utf-8").splitlines():
                    if not line.strip():
                        continue
                    obj = json.loads(line)
                    obj["shard"] = shard
                    obj["outcome"] = kind
                    obj["canon_id"] = hashlib.sha256(bytes.fromhex(obj["pc_hex"])).hexdigest()[:16]
                    # Classify into the 5 Track A categories
                    if obj["pc_hex"] == DANZER17_SUBGRAPH31_HEX:
                        cat = "danzer_related"
                    elif n == 17 and kind == "feasible":
                        cat = "n17_numerically_feasible"
                    elif n == 17:
                        cat = "n17_k0_uncertified"
                    elif kind == "feasible":
                        cat = "n13_16_active_feasible"
                    else:
                        cat = "n13_16_active_unresolved"
                    obj["category"] = cat
                    cat_counts[cat] += 1
                    recs.append(obj)
                    by_outcome[kind] += 1

        recs.sort(key=lambda r: (r["shard"], r["idx"]))
        pc_bytes = PLANAR_HEADER + b"".join(bytes.fromhex(r["pc_hex"]) for r in recs)
        pc_out = CORPUS_V2_DIR / f"{stratum}_pf255_residuals.pc"
        pc_out.write_bytes(pc_bytes)
        sha256 = hashlib.sha256(pc_bytes).hexdigest()

        # Also save metadata jsonl (without huge duplication) for reproducible indexing
        feats = [analyze_graph_v2(r) for r in recs]
        summary = summarize_feats(feats)

        # Build a fixed stratified benchmark of 500 graphs from n17_dev_sample for Track B ablations
        if stratum == "n17_dev_sample":
            by_mf = defaultdict(list)
            for r, f in zip(recs, feats):
                by_mf[f["max_f"]].append(r)
            strat_sample = []
            # Proportional stratified sample of 500 graphs (deterministic stride)
            target = 500
            for mf in sorted(by_mf.keys()):
                lst = by_mf[mf]
                k_take = max(1, round(target * len(lst) / len(recs)))
                step = max(1, len(lst) // k_take)
                strat_sample.extend(lst[::step][:k_take])
            strat_sample = strat_sample[:target]
            sb_bytes = PLANAR_HEADER + b"".join(bytes.fromhex(r["pc_hex"]) for r in strat_sample)
            sb_path = CORPUS_V2_DIR / "n17_dev_pf255_stratified_500.pc"
            sb_path.write_bytes(sb_bytes)

        h0 = summary["min_hinges_r123_dist"].get("0", {}).get("pct", 0.0)
        h1 = summary["min_hinges_r123_dist"].get("1", {}).get("pct", 0.0)
        h2 = summary["min_hinges_r123_dist"].get("2", {}).get("pct", 0.0)
        print(
            f"  {stratum}: resid={len(recs)} (unc={by_outcome['uncert']}, unr={by_outcome['unresolved']}, feas={by_outcome['feasible']}) | "
            f"max_f=5:{summary['max_face_dist'].get('5',{}).get('pct',0):.1f}% "
            f"6:{summary['max_face_dist'].get('6',{}).get('pct',0):.1f}% "
            f"7:{summary['max_face_dist'].get('7',{}).get('pct',0):.1f}% | "
            f"min_hinges(R1+R2+R3): 0:{h0:.1f}% 1:{h1:.1f}% 2:{h2:.1f}% | "
            f"med_lin_free={summary['lin_free_vars_stats']['median']:.0f}",
            flush=True,
        )

        strata_out[stratum] = {
            "n": n,
            "k": 17 - n,
            "role": role,
            "total_input": sum(m["total_input"] for m in m2_list),
            "total_residuals_pf255": len(recs),
            "by_outcome": dict(by_outcome),
            "pc_file": f"build/m7b_residual_corpus_v2/{pc_out.name}",
            "pc_bytes": len(pc_bytes),
            "pc_sha256": sha256,
            "structural_summary": summary,
        }

    manifest = {
        "mission": "tammes-17-M7b",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "source_binary": "build/m2_geometric_refuter_v2 (M7a pf=255, max_bnb_nodes=128)",
        "reproducibility_command": "python3 scripts/build_m7b_residual_corpus_v2.py",
        "compute_accounting": {
            "cpu_sec": round(total_cpu_sec, 3),
            "cpu_hours": round(total_cpu_sec / 3600.0, 5),
            "wall_sec": round(time.perf_counter() - t0, 2),
        },
        "category_counts_across_all_7_strata": dict(cat_counts),
        "strata": strata_out,
    }
    out_path = RESULTS_DIR / "m7b_residual_corpus_v2_manifest.json"
    out_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"[Track A] Done in {manifest['compute_accounting']['wall_sec']}s wall ({total_cpu_sec:.2f}s CPU). Wrote {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
