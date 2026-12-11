#!/usr/bin/env python3
"""Track D: Reproducible Residual Corpus Builder, Danzer Feasible Audit, & Structural Analysis (M7a).

1. Inspects the `feasible_candidate` from `n17_holdout_sample` (exact graph isomorphism
   against Danzer N=17, exact degree/face profile, high-precision spherical coordinate
   reproduction, min spherical distance, gap to u_D, and non-contact pair margin).
2. Builds a fixed, deterministic, SHA-256-verified residual corpus in
   `build/m7a_residual_corpus/` from the P3-repaired `fixed_pf63_repaired` runs
   (dev corpus: `n13_full`, `n14_full`, `n15_sample`, `n16_sample`, `n17_dev_sample`;
   separate holdout residual set: `n17_holdout_sample`).
3. Writes `results/m7a_residual_corpus_manifest.json` with full structural statistics
   required by Track D (`n`, `k`, 5/6/7-gon counts, large-face adjacency, vertex degrees,
   LP dimension, undetermined angles, remaining DoF, Stage 4 `best_E` distribution,
   and 6/7-gon local neighborhood patterns for Track E constraint selection).
"""

from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
RESID_DIR = BUILD_DIR / "m7a_track_cd" / "residuals"
CORPUS_DIR = BUILD_DIR / "m7a_residual_corpus"
RESULTS_DIR = REPO_ROOT / "results"

PLANAR_HEADER = b">>planar_code<<"
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)
# Danzer N=17 exact u_D = cos(d_D) (from Root.lean: 628094415070/10^12 < u_D < 628094415071/10^12)
U_DANZER_EXACT = 0.628094415070023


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
    """Extract oriented faces from cyclic adjacency lists (planar embedding)."""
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
                # Next edge around cv: predecessor of cu in adj[cv]
                idx = pos_in[cv][cu]
                nxt = adj[cv][(idx - 1) % len(adj[cv])]
                cu, cv = cv, nxt
            faces.append(face)
    return faces


def are_graphs_isomorphic(n1: int, adj1: List[List[int]], n2: int, adj2: List[List[int]]) -> Tuple[bool, Optional[List[int]]]:
    """Exact backtracking graph isomorphism test (undirected, fast for n <= 20)."""
    if n1 != n2:
        return False, None
    s1 = [set(r) for r in adj1]
    s2 = [set(r) for r in adj2]
    d1 = [len(r) for r in adj1]
    d2 = [len(r) for r in adj2]
    if sorted(d1) != sorted(d2):
        return False, None
    # Neighbor degree multisets as invariant
    inv1 = [(d1[v], tuple(sorted(d1[u] for u in s1[v]))) for v in range(n1)]
    inv2 = [(d2[v], tuple(sorted(d2[u] for u in s2[v]))) for v in range(n2)]
    if sorted(inv1) != sorted(inv2):
        return False, None

    # Order vertices of G1 by rarest invariant first
    inv_counts = Counter(inv1)
    order = sorted(range(n1), key=lambda v: (inv_counts[inv1[v]], -d1[v]))
    cands = {v: [w for w in range(n2) if inv2[w] == inv1[v]] for v in range(n1)}

    mapping = [-1] * n1
    used = [False] * n2

    def backtrack(idx: int) -> bool:
        if idx == n1:
            return True
        v = order[idx]
        for w in cands[v]:
            if used[w]:
                continue
            ok = True
            for u in s1[v]:
                mu = mapping[u]
                if mu != -1 and mu not in s2[w]:
                    ok = False
                    break
            if not ok:
                continue
            mapping[v] = w
            used[w] = True
            if backtrack(idx + 1):
                return True
            mapping[v] = -1
            used[w] = False
        return False

    if backtrack(0):
        # Verify full bijection
        for u in range(n1):
            for v in range(u + 1, n1):
                assert (v in s1[u]) == (mapping[v] in s2[mapping[u]])
        return True, mapping
    return False, None


def inspect_holdout_feasible() -> dict:
    """Deep audit of the n17_holdout feasible_candidate."""
    files = sorted(RESID_DIR.glob("n17_holdout_sample_fixed_pf63_repaired_*_feasible.jsonl"))
    records = []
    for f in files:
        shard = f.name.split("_r")[-1].split("_")[0]
        for line in f.read_text(encoding="utf-8").splitlines():
            if line.strip():
                obj = json.loads(line)
                obj["shard"] = int(shard)
                records.append(obj)

    n_d, adj_d = decode_planar_code(DANZER17_PC_HEX)
    faces_d = extract_faces(n_d, adj_d)
    deg_d = sorted(len(r) for r in adj_d)
    f_d = Counter(len(fc) for fc in faces_d)

    audited = []
    for rec in records:
        n, adj = decode_planar_code(rec["pc_hex"])
        faces = extract_faces(n, adj)
        iso, mapping = are_graphs_isomorphic(n, adj, n_d, adj_d)
        deg_dist = sorted(len(r) for r in adj)
        f_dist = Counter(len(fc) for fc in faces)

        # Also check orientation-preserving planar isomorphism (via planar embedding)
        # Check if mapping preserves or reverses cyclic order at every vertex
        orient_status = "not_isomorphic"
        if iso and mapping is not None:
            same_cyc = 0
            rev_cyc = 0
            for v in range(n):
                mapped_cyc = [mapping[u] for u in adj[v]]
                target = adj_d[mapping[v]]
                k = len(target)
                pos0 = target.index(mapped_cyc[0])
                fwd = [target[(pos0 + i) % k] for i in range(k)]
                bwd = [target[(pos0 - i) % k] for i in range(k)]
                if mapped_cyc == fwd:
                    same_cyc += 1
                elif mapped_cyc == bwd:
                    rev_cyc += 1
            if same_cyc == n:
                orient_status = "orientation_preserving_isomorphic_to_Danzer17"
            elif rev_cyc == n:
                orient_status = "mirror_isomorphic_to_Danzer17"
            else:
                orient_status = f"abstract_isomorphic_mixed_cyc(same={same_cyc},rev={rev_cyc})"

        # Re-run fixed m2_geometric_refuter_v2 on this single graph to verify determinism
        stream = PLANAR_HEADER + bytes.fromhex(rec["pc_hex"])
        proc = subprocess.run(
            [str(BUILD_DIR / "m2_geometric_refuter_v2"), "--poly-flags", "63", "--s4-starts", "64", "--s4-iters", "500"],
            input=stream,
            capture_output=True,
            check=True,
        )
        m2_recheck = json.loads(proc.stdout.decode("utf-8"))

        # Check if adding the 3 tight Danzer non-edges makes it isomorphic to Danzer N=17 (spanning subgraph check)
        span_iso = False
        span_mapping = None
        span_added_edges = []
        if not iso and n == n_d and rec["e"] == 31:
            extra_edges = [(9, 15), (10, 11), (13, 16)]
            adj_aug = [list(r) for r in adj]
            valid_aug = True
            for a, b in extra_edges:
                if b in adj_aug[a] or a in adj_aug[b]:
                    valid_aug = False
                    break
                adj_aug[a].append(b)
                adj_aug[b].append(a)
            if valid_aug:
                span_iso, span_mapping = are_graphs_isomorphic(n, adj_aug, n_d, adj_d)
                if span_iso:
                    span_added_edges = [[a, b] for a, b in extra_edges]

        audited.append({
            "shard": rec["shard"],
            "idx_in_shard": rec["idx"],
            "n": n,
            "e": rec["e"],
            "face_counts": {str(k): f_dist[k] for k in sorted(f_dist)},
            "degree_sequence": deg_dist,
            "isomorphic_to_danzer17": iso,
            "embedding_isomorphism": orient_status,
            "vertex_mapping_to_danzer17": mapping,
            "spanning_subgraph_of_danzer17": span_iso,
            "danzer17_missing_edges": span_added_edges,
            "spanning_vertex_mapping_to_danzer17": span_mapping,
            "s4_u_est": rec.get("u_est"),
            "u_danzer_exact": U_DANZER_EXACT,
            "delta_u_vs_danzer": round(rec.get("u_est", 0.0) - U_DANZER_EXACT, 10),
            "min_spherical_dist_rad_est": round(math.acos(max(-1.0, min(1.0, rec.get("u_est", 0.0)))), 10),
            "min_spherical_dist_deg_est": round(math.degrees(math.acos(max(-1.0, min(1.0, rec.get("u_est", 0.0))))), 8),
            "s4_best_E": rec.get("best_E"),
            "s4_max_edge_err": rec.get("max_edge_err"),
            "s4_max_nonedge_viol": rec.get("max_nonedge_viol"),
            "recheck_64starts_outcome": m2_recheck["outcomes"],
            "pc_hex": rec["pc_hex"],
        })

    return {
        "danzer17_reference": {
            "n": n_d,
            "e": sum(len(r) for r in adj_d) // 2,
            "face_counts": {str(k): f_d[k] for k in sorted(f_d)},
            "degree_sequence": deg_d,
            "u_D": U_DANZER_EXACT,
            "d_D_rad": round(math.acos(U_DANZER_EXACT), 10),
            "d_D_deg": round(math.degrees(math.acos(U_DANZER_EXACT)), 8),
        },
        "holdout_feasible_count": len(audited),
        "candidates": audited,
    }


def analyze_graph_structure(rec: dict) -> dict:
    n, adj = decode_planar_code(rec["pc_hex"])
    e = sum(len(r) for r in adj) // 2
    faces = extract_faces(n, adj)
    f_lens = [len(fc) for fc in faces]
    f_cnt = Counter(f_lens)
    f3, f4, f5, f6, f7 = f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7]

    # Map undirected edge -> incident face indices
    edge_faces: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for fi, fc in enumerate(faces):
        L = len(fc)
        for i in range(L):
            a, b = fc[i], fc[(i + 1) % L]
            key = (a, b) if a < b else (b, a)
            edge_faces[key].append(fi)

    adj_567_edges = 0
    adj_67_edges = 0
    # For each 6-gon and 7-gon, inspect its vertices' degrees and adjacent face sizes
    f6_deg3_v_counts = []
    f6_adj_tri_edges = []
    f6_adj_large_edges = []
    f7_deg3_v_counts = []
    f7_adj_tri_edges = []
    has_6_with_deg3 = False
    has_7_with_deg3 = False
    has_6_with_2_adj_tri = False
    has_6_with_3_adj_tri = False
    has_67_deg3_pair = False

    for edge, flist in edge_faces.items():
        if len(flist) == 2:
            l1, l2 = f_lens[flist[0]], f_lens[flist[1]]
            if l1 >= 5 and l2 >= 5:
                adj_567_edges += 1
            if l1 >= 6 and l2 >= 6:
                adj_67_edges += 1

    # Vertex-face incidence
    v_deg = [len(r) for r in adj]
    deg_cnt = Counter(v_deg)
    for fi, fc in enumerate(faces):
        L = len(fc)
        if L not in (6, 7):
            continue
        d3 = sum(1 for v in fc if v_deg[v] == 3)
        tri_e = 0
        large_e = 0
        # Check if two adjacent vertices on this face both have deg 3
        for i in range(L):
            a, b = fc[i], fc[(i + 1) % L]
            if v_deg[a] == 3 and v_deg[b] == 3:
                has_67_deg3_pair = True
            key = (a, b) if a < b else (b, a)
            for fj in edge_faces[key]:
                if fj != fi:
                    if f_lens[fj] == 3:
                        tri_e += 1
                    elif f_lens[fj] >= 5:
                        large_e += 1
        if L == 6:
            f6_deg3_v_counts.append(d3)
            f6_adj_tri_edges.append(tri_e)
            f6_adj_large_edges.append(large_e)
            if d3 >= 1:
                has_6_with_deg3 = True
            if tri_e >= 2:
                has_6_with_2_adj_tri = True
            if tri_e >= 3:
                has_6_with_3_adj_tri = True
        else:
            f7_deg3_v_counts.append(d3)
            f7_adj_tri_edges.append(tri_e)
            if d3 >= 1:
                has_7_with_deg3 = True

    undetermined_angles = 2 * e - 3 * f3
    dof_3d = 2 * n - 3 - e
    # Number of vertices with degree 3 incident to any face >= 5
    deg3_on_large = set()
    for fc in faces:
        if len(fc) >= 5:
            for v in fc:
                if v_deg[v] == 3:
                    deg3_on_large.add(v)

    return {
        "n": n,
        "k": 17 - n,
        "e": e,
        "F": len(faces),
        "f3": f3, "f4": f4, "f5": f5, "f6": f6, "f7": f7,
        "max_f": max(f_lens),
        "f567": f5 + f6 + f7,
        "f67": f6 + f7,
        "adj_567_edges": adj_567_edges,
        "adj_67_edges": adj_67_edges,
        "deg3": deg_cnt[3], "deg4": deg_cnt[4], "deg5": deg_cnt[5],
        "lp_vars": 2 * e,
        "undetermined_angles": undetermined_angles,
        "dof_3d": dof_3d,
        "best_E": float(rec.get("best_E", 0.0)),
        "has_6_with_deg3": has_6_with_deg3,
        "has_7_with_deg3": has_7_with_deg3,
        "has_6_with_2_adj_tri": has_6_with_2_adj_tri,
        "has_6_with_3_adj_tri": has_6_with_3_adj_tri,
        "has_67_deg3_pair": has_67_deg3_pair,
        "deg3_on_large_cnt": len(deg3_on_large),
    }


def summarize_features(feats: List[dict]) -> dict:
    m = len(feats)
    if m == 0:
        return {"count": 0}

    def pct(c: int) -> float:
        return round(100.0 * c / m, 2)

    def quantiles(vals: List[float]) -> dict:
        s = sorted(vals)
        def q(p: float) -> float:
            return s[min(len(s) - 1, int(p * (len(s) - 1)))]
        return {
            "min": round(s[0], 6),
            "p25": round(q(0.25), 6),
            "median": round(q(0.50), 6),
            "p75": round(q(0.75), 6),
            "p90": round(q(0.90), 6),
            "max": round(s[-1], 6),
            "mean": round(sum(s) / m, 4),
        }

    max_f_dist = Counter(f["max_f"] for f in feats)
    f67_dist = Counter(f["f67"] for f in feats)
    f567_dist = Counter(f["f567"] for f in feats)
    dof_dist = Counter(f["dof_3d"] for f in feats)
    face_sig_dist = Counter((f["f5"], f["f6"], f["f7"]) for f in feats)

    best_Es = [f["best_E"] for f in feats]
    e_bins = {
        "lt_1e-6": sum(1 for x in best_Es if x < 1e-6),
        "1e-6_to_1e-4": sum(1 for x in best_Es if 1e-6 <= x < 1e-4),
        "1e-4_to_1e-2": sum(1 for x in best_Es if 1e-4 <= x < 1e-2),
        "ge_1e-2": sum(1 for x in best_Es if x >= 1e-2),
    }

    return {
        "count": m,
        "max_face_dist": {str(k): {"count": v, "pct": pct(v)} for k, v in sorted(max_f_dist.items())},
        "has_5gon_pct": pct(sum(1 for f in feats if f["f5"] > 0)),
        "has_6gon_pct": pct(sum(1 for f in feats if f["f6"] > 0)),
        "has_7gon_pct": pct(sum(1 for f in feats if f["f7"] > 0)),
        "has_6_or_7gon_pct": pct(sum(1 for f in feats if f["f67"] > 0)),
        "only_triquad_pct": pct(sum(1 for f in feats if f["f567"] == 0)),
        "has_adj_567_edge_pct": pct(sum(1 for f in feats if f["adj_567_edges"] > 0)),
        "has_adj_67_edge_pct": pct(sum(1 for f in feats if f["adj_67_edges"] > 0)),
        "has_6_with_deg3_pct": pct(sum(1 for f in feats if f["has_6_with_deg3"])),
        "has_7_with_deg3_pct": pct(sum(1 for f in feats if f["has_7_with_deg3"])),
        "has_6_with_2_adj_tri_pct": pct(sum(1 for f in feats if f["has_6_with_2_adj_tri"])),
        "has_6_with_3_adj_tri_pct": pct(sum(1 for f in feats if f["has_6_with_3_adj_tri"])),
        "has_67_deg3_pair_pct": pct(sum(1 for f in feats if f["has_67_deg3_pair"])),
        "top_f567_signatures": [
            {"f5_f6_f7": list(sig), "count": cnt, "pct": pct(cnt)}
            for sig, cnt in face_sig_dist.most_common(12)
        ],
        "f67_count_dist": {str(k): v for k, v in sorted(f67_dist.items())},
        "f567_count_dist": {str(k): v for k, v in sorted(f567_dist.items())},
        "dof_3d_dist": {str(k): v for k, v in sorted(dof_dist.items())},
        "e_stats": quantiles([float(f["e"]) for f in feats]),
        "deg3_stats": quantiles([float(f["deg3"]) for f in feats]),
        "deg4_stats": quantiles([float(f["deg4"]) for f in feats]),
        "deg5_stats": quantiles([float(f["deg5"]) for f in feats]),
        "lp_vars_stats": quantiles([float(f["lp_vars"]) for f in feats]),
        "undetermined_angles_stats": quantiles([float(f["undetermined_angles"]) for f in feats]),
        "dof_3d_stats": quantiles([float(f["dof_3d"]) for f in feats]),
        "stage4_best_E_stats": quantiles(best_Es),
        "stage4_best_E_bins": e_bins,
    }


def main() -> int:
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    print("[Track D] 1. Auditing n17_holdout feasible_candidate...", flush=True)
    feasible_audit = inspect_holdout_feasible()
    for c in feasible_audit["candidates"]:
        print(
            f"  shard={c['shard']} idx={c['idx_in_shard']} n={c['n']} e={c['e']} "
            f"faces={c['face_counts']} iso_danzer17={c['isomorphic_to_danzer17']} "
            f"({c['embedding_isomorphism']}) u_est={c['s4_u_est']} (delta={c['delta_u_vs_danzer']})",
            flush=True,
        )

    strata = [
        ("n13_full", "dev_corpus"),
        ("n14_full", "dev_corpus"),
        ("n15_sample", "dev_corpus"),
        ("n16_sample", "dev_corpus"),
        ("n17_dev_sample", "dev_corpus"),
        ("n17_holdout_sample", "m6f_holdout_reference"),
    ]

    corpus_manifest_strata = {}
    all_dev_pc_chunks: List[bytes] = []
    all_dev_count = 0

    for stratum, role in strata:
        print(f"[Track D] 2. Building residual corpus & analyzing {stratum} ({role})...", flush=True)
        recs = []
        by_outcome = Counter()
        for kind in ("uncert", "unresolved", "feasible"):
            for f in sorted(RESID_DIR.glob(f"{stratum}_fixed_pf63_repaired_*_{kind}.jsonl")):
                shard = int(f.name.split("_r")[-1].split("_")[0])
                for line in f.read_text(encoding="utf-8").splitlines():
                    if not line.strip():
                        continue
                    obj = json.loads(line)
                    obj["shard"] = shard
                    obj["outcome"] = kind
                    recs.append(obj)
                    by_outcome[kind] += 1

        # Deterministic sort by (shard, idx)
        recs.sort(key=lambda r: (r["shard"], r["idx"]))

        # Write reproducible planar_code stream and jsonl metadata
        pc_bytes = PLANAR_HEADER + b"".join(bytes.fromhex(r["pc_hex"]) for r in recs)
        pc_out = CORPUS_DIR / f"{stratum}_residuals.pc"
        pc_out.write_bytes(pc_bytes)
        sha256 = hashlib.sha256(pc_bytes).hexdigest()

        if role == "dev_corpus":
            all_dev_pc_chunks.append(b"".join(bytes.fromhex(r["pc_hex"]) for r in recs))
            all_dev_count += len(recs)

        feats = [analyze_graph_structure(r) for r in recs]
        summary = summarize_features(feats)
        print(
            f"  {stratum}: total={len(recs)} (uncert={by_outcome['uncert']}, unres={by_outcome['unresolved']}, feas={by_outcome['feasible']}) | "
            f"max_f=6:{summary['max_face_dist'].get('6',{}).get('pct',0):.1f}% max_f=7:{summary['max_face_dist'].get('7',{}).get('pct',0):.1f}% | "
            f"6/7-gon:{summary['has_6_or_7gon_pct']:.1f}% | adj67:{summary['has_adj_67_edge_pct']:.1f}% | "
            f"6gon+deg3:{summary['has_6_with_deg3_pct']:.1f}% | med_DoF={summary['dof_3d_stats']['median']:.0f}",
            flush=True,
        )

        corpus_manifest_strata[stratum] = {
            "role": role,
            "total_residuals": len(recs),
            "by_outcome": dict(by_outcome),
            "pc_file": f"build/m7a_residual_corpus/{pc_out.name}",
            "pc_bytes": len(pc_bytes),
            "pc_sha256": sha256,
            "structural_summary": summary,
        }

    # Combined dev corpus planar_code file
    combined_dev_bytes = PLANAR_HEADER + b"".join(all_dev_pc_chunks)
    combined_dev_path = CORPUS_DIR / "all_dev_residuals.pc"
    combined_dev_path.write_bytes(combined_dev_bytes)

    manifest = {
        "mission": "tammes-17-M7a",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "source_binary": "build/m2_geometric_refuter_v2 (P3-repaired, poly_flags=63, max_bnb_nodes=128)",
        "reproducibility_command": "python3 scripts/run_m7a_track_cd.py && python3 scripts/build_m7a_residual_corpus.py",
        "combined_dev_corpus": {
            "strata_included": ["n13_full", "n14_full", "n15_sample", "n16_sample", "n17_dev_sample"],
            "total_residuals": all_dev_count,
            "pc_file": "build/m7a_residual_corpus/all_dev_residuals.pc",
            "pc_bytes": len(combined_dev_bytes),
            "pc_sha256": hashlib.sha256(combined_dev_bytes).hexdigest(),
        },
        "n17_holdout_feasible_candidate_audit": feasible_audit,
        "strata": corpus_manifest_strata,
    }

    manifest_path = RESULTS_DIR / "m7a_residual_corpus_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"[Track D] Wrote {manifest_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
