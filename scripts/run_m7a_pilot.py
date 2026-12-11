#!/usr/bin/env python3
"""Track E: Full M7a Residual Resolution Pilot, Positive Controls, & Unseen N=17 Holdout.

Executes and records into `results/m7a_residual_pilot.json` (never modifying
historical `results/m6f_geometric_pilot.json`):
1. All three 128-bit MPFR lemma proofs (`5gon`, `p5-chain`, `6gon`).
2. Positive controls under `pf=255` (zero false refutations):
   - Danzer N=17 (7 isomorphic/mirror copies)
   - Holdout `feasible_candidate` (shard=8500, idx=5603; 31-edge Danzer spanning subgraph)
   - Non-Danzer feasible spherical graphs (`n13_full` & `n16_sample` high-precision feasible controls)
3. Paired ablation on `build/m7a_residual_corpus/n17_dev_sample_residuals.pc` (5,683 graphs):
   `pf=63` (P3-repaired baseline), `pf=127` (+P5), `pf=191` (+P6), `pf=255` (+P5+P6),
   plus 100% strict MPFR verification of all emitted `pf=255` certificates.
4. Full paired E2 stream evaluation across all 6 cached strata (`n13_full`..`n17_holdout_sample`)
   comparing P3-repaired `pf=63` vs M7a `pf=255`, with 100% strict MPFR verification of sampled certs.
5. Brand-new unseen `n=17` holdout (`n17_unseen_holdout_m7a`: 10 fresh disjoint shards
   `250, 1250, ..., 9250 / 10000`) generated via `plantri_m6 -p -f7 17 | independent_class_filter_m6_fast`,
   evaluated under BOTH `pf=63` and `pf=255`, with 100% strict MPFR verification of sampled certs.
6. Full-space N=17 end-to-end projections and compute accounting.
"""

from __future__ import annotations

import concurrent.futures
import json
import math
import os
import platform
import random
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
CACHE_DIR = BUILD_DIR / "m6f_cache"
UNSEEN_CACHE_DIR = BUILD_DIR / "m7a_unseen_cache"
CERT_DIR = BUILD_DIR / "m7a_pilot_certs"
CORPUS_DIR = BUILD_DIR / "m7a_residual_corpus"
TRACK_C_JSON = BUILD_DIR / "m7a_track_cd" / "track_c_paired_baseline.json"
TRACK_C_RESID_DIR = BUILD_DIR / "m7a_track_cd" / "residuals"

PLANTRI_BIN = BUILD_DIR / "plantri_m6"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_V2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

PLANAR_HEADER = b">>planar_code<<"
WORKERS = 10
BUDGET_CAP_CPU_HOURS = 10.0

DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)
# Regular icosahedron (n=12, e=30, 20 triangles) is n=12, while we also test
# real n=13..17 feasible spherical graphs from the E2 stream.

CACHED_STRATA = [
    ("n13_full", 13, 1, [0], 50),
    ("n14_full", 14, 20, list(range(20)), 500),
    ("n15_sample", 15, 200, [i * 20 for i in range(10)], 500),
    ("n16_sample", 16, 1000, [i * 100 for i in range(10)], 1000),
    ("n17_dev_sample", 17, 10000, [i * 1000 for i in range(10)], 500),
    ("n17_holdout_sample", 17, 10000, [500 + i * 1000 for i in range(10)], 500),
]
UNSEEN_N17_SHARDS = [250 + i * 1000 for i in range(10)]


def parse_plantri_cpu(stderr_text: str) -> float:
    for line in stderr_text.splitlines():
        if "cpu=" in line:
            try:
                return float(line.split("cpu=")[1].strip().split()[0])
            except (IndexError, ValueError):
                pass
    return 0.0


def mean_ci95(values: List[float], scale: float = 1.0) -> Tuple[float, List[float]]:
    m = len(values)
    if m == 0:
        return 0.0, [0.0, 0.0]
    mean = sum(values) / m
    if m == 1:
        return mean * scale, [mean * scale, mean * scale]
    var = sum((x - mean) ** 2 for x in values) / (m - 1)
    se = math.sqrt(var / m)
    t_crit = 2.262 if m <= 10 else 2.093
    half = t_crit * se * scale
    est = mean * scale
    return est, [max(0.0, est - half), est + half]


def run_mpfr_lemma_proofs() -> Tuple[dict, float]:
    out = {}
    cpu_s = 0.0
    for key, flag in (
        ("p2_5gon", "--verify-5gon-lemmas"),
        ("p5_4chain", "--verify-p5-chain-lemma"),
        ("p6_6gon", "--verify-6gon-lemmas"),
    ):
        proc = subprocess.run([str(VERIFIER_BIN), flag], capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        if not res.get("proved"):
            raise RuntimeError(f"HARD STOP: MPFR lemma proof failed for {key}: {res}")
        out[key] = res
        cpu_s += float(res.get("elapsed_ms", 0.0)) / 1000.0
    return out, cpu_s


def build_danzer_copies() -> bytes:
    raw = bytes.fromhex(DANZER17_PC_HEX)
    n = raw[0]
    nbrs, pos = [], 1
    for _ in range(n):
        row = []
        while raw[pos] != 0:
            row.append(raw[pos] - 1)
            pos += 1
        pos += 1
        nbrs.append(row)

    def encode(nb) -> bytes:
        out = bytearray([len(nb)])
        for r in nb:
            for v in r:
                out.append(v + 1)
            out.append(0)
        return bytes(out)

    rng = random.Random(20261212)
    records = [raw]
    for _ in range(5):
        perm = list(range(n))
        rng.shuffle(perm)
        nn = [None] * n
        for ov in range(n):
            nn[perm[ov]] = [perm[u] for u in nbrs[ov]]
        records.append(encode(nn))
    records.append(encode([list(reversed(r)) for r in nbrs]))
    return PLANAR_HEADER + b"".join(records)


def run_positive_controls() -> Tuple[dict, float]:
    cpu_s = 0.0
    results = {}

    # 1. Danzer N=17 (7 copies)
    danzer_stream = build_danzer_copies()
    proc = subprocess.run([str(M2_V2_BIN), "--poly-flags", "255"], input=danzer_stream, capture_output=True, check=True)
    dres = json.loads(proc.stdout.decode("utf-8"))
    cpu_s += float(dres["cpu_sec"])
    if dres["outcomes"]["certified_refutation"] != 0 or dres["outcomes"]["feasible_candidate"] != 7:
        raise RuntimeError(f"HARD STOP: Danzer N=17 positive control failed under pf=255: {dres}")
    results["danzer17_7copies_pf255"] = {
        "tested": 7,
        "certified_refutation": dres["outcomes"]["certified_refutation"],
        "feasible_candidate": dres["outcomes"]["feasible_candidate"],
        "conservation_ok": dres["conservation_ok"],
    }

    # 2. Holdout 31-edge Danzer spanning subgraph (shard=8500, idx=5603)
    feas_files = sorted(TRACK_C_RESID_DIR.glob("n17_holdout_sample_fixed_pf63_repaired_*_feasible.jsonl"))
    holdout_hexes = []
    for ff in feas_files:
        for line in ff.read_text(encoding="utf-8").splitlines():
            if line.strip():
                holdout_hexes.append(json.loads(line)["pc_hex"])
    if not holdout_hexes:
        raise RuntimeError("Missing n17_holdout feasible_candidate")
    h_stream = PLANAR_HEADER + b"".join(bytes.fromhex(h) for h in holdout_hexes)
    proc = subprocess.run(
        [str(M2_V2_BIN), "--poly-flags", "255", "--s4-starts", "32", "--s4-iters", "500"],
        input=h_stream,
        capture_output=True,
        check=True,
    )
    hres = json.loads(proc.stdout.decode("utf-8"))
    cpu_s += float(hres["cpu_sec"])
    if hres["outcomes"]["certified_refutation"] != 0 or hres["outcomes"]["feasible_candidate"] != len(holdout_hexes):
        raise RuntimeError(f"HARD STOP: Danzer spanning subgraph positive control failed under pf=255: {hres}")
    results["danzer17_31edge_spanning_subgraph_pf255"] = {
        "tested": len(holdout_hexes),
        "certified_refutation": hres["outcomes"]["certified_refutation"],
        "feasible_candidate": hres["outcomes"]["feasible_candidate"],
        "conservation_ok": hres["conservation_ok"],
    }

    # 3. Non-Danzer feasible positive controls: tight realizable graphs (best_E < 1e-10) from n13_full and n16_sample
    for stratum in ("n13_full", "n16_sample"):
        recs = []
        for ff in sorted(TRACK_C_RESID_DIR.glob(f"{stratum}_fixed_pf63_repaired_*_feasible.jsonl")):
            for line in ff.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                obj = json.loads(line)
                if float(obj.get("best_E", 1.0)) < 1e-10:
                    recs.append(obj["pc_hex"])
        stream = PLANAR_HEADER + b"".join(bytes.fromhex(h) for h in recs)
        proc = subprocess.run([str(M2_V2_BIN), "--poly-flags", "255"], input=stream, capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        cpu_s += float(res["cpu_sec"])
        if res["outcomes"]["certified_refutation"] != 0:
            raise RuntimeError(f"HARD STOP: Non-Danzer feasible control {stratum} falsely refuted under pf=255: {res}")
        results[f"non_danzer_{stratum}_tight_feasible_pf255"] = {
            "tested": len(recs),
            "certified_refutation": res["outcomes"]["certified_refutation"],
            "feasible_candidate": res["outcomes"]["feasible_candidate"],
            "unresolved": res["outcomes"]["unresolved"],
            "conservation_ok": res["conservation_ok"],
        }

    return results, cpu_s


def run_residual_ablation() -> Tuple[dict, float]:
    """Paired ablation on fixed n17_dev_sample residual corpus (5,683 graphs)."""
    pc_path = CORPUS_DIR / "n17_dev_sample_residuals.pc"
    variants = [
        ("pf63_repaired_baseline", 63, False),
        ("pf127_plus_P5_4chain", 127, False),
        ("pf191_plus_P6_6gon", 191, False),
        ("pf255_plus_P5_P6", 255, True),
    ]
    out = {}
    cpu_s = 0.0
    for vname, pf, verify_all in variants:
        cmd = [str(M2_V2_BIN), "--poly-flags", str(pf), "--max-bnb-nodes", "128"]
        cert_file = CERT_DIR / f"dev_resid_{vname}_all.jsonl"
        if verify_all:
            cmd.extend(["--certs-out", str(cert_file)])
        with open(pc_path, "rb") as fp:
            proc = subprocess.run(cmd, stdin=fp, capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        cpu_s += float(res["cpu_sec"])
        mpfr = None
        if verify_all:
            vproc = subprocess.run([str(VERIFIER_BIN), str(cert_file)], capture_output=True, check=True)
            mpfr = json.loads(vproc.stdout.decode("utf-8"))
            cpu_s += float(mpfr["total_verify_ms"]) / 1000.0
            if mpfr["failed"] != 0:
                raise RuntimeError(f"HARD STOP: MPFR verification failed on dev residual ablation {vname}: {mpfr}")
        tot = res["total_input"]
        cert = res["outcomes"]["certified_refutation"]
        rem = tot - cert
        out[vname] = {
            "poly_flags": pf,
            "input_residuals": tot,
            "newly_certified": cert,
            "residual_reduction_pct": round(100.0 * cert / tot, 2) if tot else 0.0,
            "remaining_residuals": rem,
            "stages": {
                "S1": res["stages"]["S1_angle_lp"]["certified"],
                "S2": res["stages"]["S2_interval_prop"]["certified"],
                "S3_rigid": res["stages"]["S3_3d_ia_tree"]["certified_rigid"],
                "S3_tree": res["stages"]["S3_3d_ia_tree"]["certified_tree"],
            },
            "stratified_by_max_face": {
                "max_face_le_6": {
                    "total": res["stratified_by_max_face"]["max_face_le_6"]["total"],
                    "certified": res["stratified_by_max_face"]["max_face_le_6"]["certified"],
                },
                "max_face_eq_7": {
                    "total": res["stratified_by_max_face"]["max_face_eq_7"]["total"],
                    "certified": res["stratified_by_max_face"]["max_face_eq_7"]["certified"],
                },
            },
            "cpu_sec": round(float(res["cpu_sec"]), 4),
            "strict_mpfr_verification": mpfr,
        }
    return out, cpu_s


def run_one_shard(pc_path: Path, poly_flags: int, cert_path: Path, cert_every: int) -> dict:
    cmd = [
        str(M2_V2_BIN),
        "--poly-flags", str(poly_flags),
        "--max-bnb-nodes", "128",
        "--certs-out", str(cert_path),
        "--cert-sample-every", str(cert_every),
    ]
    with open(pc_path, "rb") as fp:
        proc = subprocess.run(cmd, stdin=fp, capture_output=True, check=True)
    res = json.loads(proc.stdout.decode("utf-8"))
    if not res["conservation_ok"] or res["outcomes"]["error"] != 0:
        raise RuntimeError(f"Conservation/error failure on {pc_path}: {res}")
    return res


def ensure_unseen_n17_shard(res_idx: int, mod: int = 10000) -> dict:
    pc_path = UNSEEN_CACHE_DIR / f"n17_unseen_r{res_idx}_m{mod}.pc"
    meta_path = UNSEEN_CACHE_DIR / f"n17_unseen_r{res_idx}_m{mod}.meta.json"
    if pc_path.exists() and meta_path.exists():
        return json.loads(meta_path.read_text(encoding="utf-8"))

    plantri_cmd = [str(PLANTRI_BIN), "-p", "-f7", "17", f"{res_idx}/{mod}"]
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
        raise RuntimeError(f"Unseen E2 generation failed on {res_idx}/{mod}: rc=({p1.returncode},{p2.returncode})")
    gen_cpu = parse_plantri_cpu(p1_err.decode("utf-8", errors="replace"))
    meta = {
        "res": res_idx,
        "mod": mod,
        "pc_file": str(pc_path),
        "pc_bytes": pc_path.stat().st_size,
        "gen_cpu_sec": round(gen_cpu, 4),
        "wall_sec": round(wall_s, 4),
    }
    meta_path.write_text(json.dumps(meta), encoding="utf-8")
    return meta


def aggregate_stratum(
    stratum: str,
    label: str,
    n: int,
    mod: int,
    shards: List[int],
    m2_list: List[dict],
    cert_paths: List[Path],
) -> Tuple[dict, float]:
    tot_in = sum(m["total_input"] for m in m2_list)
    outcomes = {
        k: sum(m["outcomes"][k] for m in m2_list)
        for k in ("certified_refutation", "uncertified_numerical_rejection", "unresolved", "feasible_candidate", "error")
    }
    s1 = sum(m["stages"]["S1_angle_lp"]["certified"] for m in m2_list)
    s2 = sum(m["stages"]["S2_interval_prop"]["certified"] for m in m2_list)
    s3r = sum(m["stages"]["S3_3d_ia_tree"]["certified_rigid"] for m in m2_list)
    s3t = sum(m["stages"]["S3_3d_ia_tree"]["certified_tree"] for m in m2_list)
    s3c = sum(m["stages"]["S3_3d_ia_tree"]["capped"] for m in m2_list)
    m2_cpu = sum(float(m["cpu_sec"]) for m in m2_list)
    mean_ms = sum(m["timing_ms"]["mean"] * m["total_input"] for m in m2_list) / tot_in if tot_in else 0.0

    comb = CERT_DIR / f"{stratum}_{label}_combined.jsonl"
    with open(comb, "wb") as out_fp:
        for cp in cert_paths:
            if cp.exists():
                out_fp.write(cp.read_bytes())
    vproc = subprocess.run([str(VERIFIER_BIN), str(comb)], capture_output=True, check=True)
    mpfr = json.loads(vproc.stdout.decode("utf-8"))
    if mpfr["failed"] != 0:
        raise RuntimeError(f"HARD STOP: Strict MPFR verify FAILED on {stratum}/{label}: {mpfr}")
    verify_cpu = float(mpfr["total_verify_ms"]) / 1000.0
    cert_bytes = comb.stat().st_size
    certs_written = sum(int(m["certs_written"]) for m in m2_list)

    out = {
        "total_input": tot_in,
        "outcomes": outcomes,
        "certified_rate": round(outcomes["certified_refutation"] / tot_in, 6) if tot_in else 0.0,
        "residual_count": tot_in - outcomes["certified_refutation"],
        "residual_rate": round((tot_in - outcomes["certified_refutation"]) / tot_in, 6) if tot_in else 0.0,
        "stages": {"S1": s1, "S2": s2, "S3_rigid": s3r, "S3_tree": s3t, "S3_capped": s3c},
        "mean_ms_per_graph": round(mean_ms, 6),
        "m2_cpu_sec": round(m2_cpu, 4),
        "refutations_per_cpu_sec": round(outcomes["certified_refutation"] / m2_cpu, 2) if m2_cpu > 0 else 0.0,
        "mean_bytes_per_cert": round(cert_bytes / certs_written, 2) if certs_written else 0.0,
        "strict_mpfr_verification": mpfr,
    }
    if len(shards) < mod:
        est_in, ci_in = mean_ci95([float(m["total_input"]) for m in m2_list], scale=float(mod))
        est_rem, ci_rem = mean_ci95([float(m["stages"]["S3_3d_ia_tree"]["capped"]) for m in m2_list], scale=float(mod))
        est_m2_h, ci_m2_h = mean_ci95([float(m["cpu_sec"]) / 3600.0 for m in m2_list], scale=float(mod))
        out["full_n_estimate"] = {
            "estimated_total_input": round(est_in, 1),
            "ci95_total_input": [round(ci_in[0], 1), round(ci_in[1], 1)],
            "estimated_residual": round(est_rem, 1),
            "ci95_residual": [round(ci_rem[0], 1), round(ci_rem[1], 1)],
            "estimated_m2_cpu_hours": round(est_m2_h, 4),
            "ci95_m2_cpu_hours": [round(ci_m2_h[0], 4), round(ci_m2_h[1], 4)],
        }
    return out, m2_cpu + verify_cpu


def main() -> int:
    UNSEEN_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    t_all = time.perf_counter()
    track_c = json.loads(TRACK_C_JSON.read_text(encoding="utf-8"))
    pilot_cpu_sec = 0.0

    print("[M7a Pilot] 1. Running all three 128-bit MPFR lemma proofs...", flush=True)
    lemmas, c = run_mpfr_lemma_proofs()
    pilot_cpu_sec += c
    for k, v in lemmas.items():
        print(f"  {k}: proved={v['proved']} boxes={v['boxes_total']} elapsed_ms={v['elapsed_ms']:.1f}", flush=True)

    print("[M7a Pilot] 2. Running Danzer & non-Danzer feasible positive controls under pf=255...", flush=True)
    pos_controls, c = run_positive_controls()
    pilot_cpu_sec += c
    for k, v in pos_controls.items():
        print(f"  {k}: {v}", flush=True)

    print("[M7a Pilot] 3. Running paired ablation on n17_dev_sample residuals (5,683 graphs)...", flush=True)
    ablation, c = run_residual_ablation()
    pilot_cpu_sec += c
    for k, v in ablation.items():
        print(
            f"  {k}: newly_certified={v['newly_certified']}/{v['input_residuals']} "
            f"(-{v['residual_reduction_pct']:.2f}% residuals, rem={v['remaining_residuals']})",
            flush=True,
        )

    print("[M7a Pilot] 4. Evaluating pf=255 across all 6 cached E2 strata...", flush=True)
    strata_eval = {}
    for stratum, n, mod, shards, cert_every in CACHED_STRATA:
        pc_paths = [CACHE_DIR / f"{stratum}_r{r}_m{mod}.pc" for r in shards]
        cert_paths = [CERT_DIR / f"{stratum}_pf255_r{r}.jsonl" for r in shards]

        def _w(i: int) -> dict:
            return run_one_shard(pc_paths[i], 255, cert_paths[i], cert_every)

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(shards))) as ex:
            m2_list = list(ex.map(_w, range(len(shards))))
        agg_255, c = aggregate_stratum(stratum, "pf255", n, mod, shards, m2_list, cert_paths)
        pilot_cpu_sec += c

        base_63 = track_c["strata"][stratum]["variants"]["fixed_pf63_repaired"]
        rem_63 = base_63["total_input"] - base_63["outcomes"]["certified_refutation"]
        rem_255 = agg_255["residual_count"]
        red_pct = round(100.0 * (rem_63 - rem_255) / rem_63, 2) if rem_63 > 0 else 0.0
        mpfr = agg_255["strict_mpfr_verification"]
        print(
            f"  {stratum} (in={agg_255['total_input']}): "
            f"pf63={base_63['certified_rate']*100:.2f}% (rem={rem_63}) -> "
            f"pf255={agg_255['certified_rate']*100:.2f}% (rem={rem_255}, -{red_pct:.2f}% resid) | "
            f"MPFR={mpfr['passed']}/{mpfr['total_checked']} PASS @ {mpfr['mean_ms_per_cert']:.3f} ms/cert",
            flush=True,
        )
        strata_eval[stratum] = {
            "n": n,
            "mod": mod,
            "shards": shards,
            "pf63_repaired": {
                "total_input": base_63["total_input"],
                "outcomes": base_63["outcomes"],
                "certified_rate": base_63["certified_rate"],
                "residual_count": rem_63,
                "stages": base_63["stages"],
                "cpu_sec": base_63["cpu_sec"],
                "strict_mpfr_verification": base_63["strict_mpfr_verification"],
            },
            "pf255_m7a": agg_255,
            "delta_pf255_vs_pf63": {
                "newly_certified": rem_63 - rem_255,
                "residual_reduction_pct": red_pct,
                "certified_rate_gain_pp": round((agg_255["certified_rate"] - base_63["certified_rate"]) * 100.0, 4),
            },
        }

    print("[M7a Pilot] 5. Generating & evaluating BRAND-NEW unseen n=17 holdout (shards 250,1250..9250/10000)...", flush=True)
    t_un = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        unseen_metas = list(ex.map(lambda r: ensure_unseen_n17_shard(r, 10000), UNSEEN_N17_SHARDS))
    unseen_metas.sort(key=lambda m: m["res"])
    unseen_gen_cpu = sum(m["gen_cpu_sec"] for m in unseen_metas)
    pilot_cpu_sec += unseen_gen_cpu
    print(f"  Unseen E2 generation done in {time.perf_counter()-t_un:.1f}s wall (E2 CPU={unseen_gen_cpu:.1f}s)", flush=True)

    unseen_pc = [Path(m["pc_file"]) for m in unseen_metas]
    unseen_out = {}
    for label, pf in (("pf63_repaired", 63), ("pf255_m7a", 255)):
        cert_paths = [CERT_DIR / f"n17_unseen_{label}_r{r}.jsonl" for r in UNSEEN_N17_SHARDS]

        def _wu(i: int) -> dict:
            return run_one_shard(unseen_pc[i], pf, cert_paths[i], 500)

        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
            m2_list = list(ex.map(_wu, range(len(UNSEEN_N17_SHARDS))))
        agg, c = aggregate_stratum("n17_unseen_holdout_m7a", label, 17, 10000, UNSEEN_N17_SHARDS, m2_list, cert_paths)
        pilot_cpu_sec += c
        unseen_out[label] = agg

    u63 = unseen_out["pf63_repaired"]
    u255 = unseen_out["pf255_m7a"]
    u_red = round(100.0 * (u63["residual_count"] - u255["residual_count"]) / u63["residual_count"], 2)
    print(
        f"  n17_unseen_holdout_m7a (in={u255['total_input']}): "
        f"pf63={u63['certified_rate']*100:.2f}% (rem={u63['residual_count']}) -> "
        f"pf255={u255['certified_rate']*100:.2f}% (rem={u255['residual_count']}, -{u_red:.2f}% resid) | "
        f"MPFR={u255['strict_mpfr_verification']['passed']}/{u255['strict_mpfr_verification']['total_checked']} PASS",
        flush=True,
    )
    strata_eval["n17_unseen_holdout_m7a"] = {
        "n": 17,
        "mod": 10000,
        "shards": UNSEEN_N17_SHARDS,
        "gen_cpu_sec": round(unseen_gen_cpu, 4),
        "pf63_repaired": u63,
        "pf255_m7a": u255,
        "delta_pf255_vs_pf63": {
            "newly_certified": u63["residual_count"] - u255["residual_count"],
            "residual_reduction_pct": u_red,
            "certified_rate_gain_pp": round((u255["certified_rate"] - u63["certified_rate"]) * 100.0, 4),
        },
    }

    # Full-space projections (using M6d E2 baseline + M7a pf=255)
    m6d = json.loads((RESULTS_DIR / "m6d_scaling_pilot.json").read_text(encoding="utf-8"))
    e2_base = {
        13: (14271.0, m6d["phases"]["n13"]["runs"]["n13_f7_E2"]["total_cpu_sec"] / 3600.0),
        14: (145562.0, m6d["phases"]["n14"]["n14_f7_E2"]["observed"]["total_cpu_hours"]),
        15: (m6d["phases"]["n15_sample"]["full_run_estimate"]["estimated_survivors"],
             m6d["phases"]["n15_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]),
        16: (m6d["phases"]["n16_sample"]["full_run_estimate"]["estimated_survivors"],
             m6d["phases"]["n16_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]),
        17: (m6d["phases"]["n17_sample"]["full_run_estimate"]["estimated_survivors"],
             m6d["phases"]["n17_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]),
    }

    def build_proj(n17_key: str) -> dict:
        kmap = {13: "n13_full", 14: "n14_full", 15: "n15_sample", 16: "n16_sample", 17: n17_key}
        by_n = {}
        t_surv = t_e2 = t_m2 = t_cert = t_rem63 = t_rem255 = t_mpfr = 0.0
        for n in (13, 14, 15, 16, 17):
            s = strata_eval[kmap[n]]
            v63 = s["pf63_repaired"]
            v255 = s["pf255_m7a"]
            surv, e2_h = e2_base[n]
            m2_h = surv * (v255["mean_ms_per_graph"] / 1000.0) / 3600.0
            cert_n = surv * v255["certified_rate"]
            rem_63 = surv * (1.0 - v63["certified_rate"])
            rem_255 = surv * v255["residual_rate"]
            mpfr_h = cert_n * (v255["strict_mpfr_verification"]["mean_ms_per_cert"] / 1000.0) / 3600.0
            by_n[str(n)] = {
                "estimated_e2_survivors": round(surv, 1),
                "e2_enum_cpu_hours": round(e2_h, 4),
                "m2_pf255_cpu_hours": round(m2_h, 4),
                "pf63_certified_rate": v63["certified_rate"],
                "pf255_certified_rate": v255["certified_rate"],
                "estimated_residual_pf63": round(rem_63, 1),
                "estimated_residual_pf255": round(rem_255, 1),
                "residual_reduction_pct": round(100.0 * (rem_63 - rem_255) / rem_63, 2) if rem_63 > 0 else 0.0,
                "strict_mpfr_verify_cpu_hours": round(mpfr_h, 2),
            }
            t_surv += surv
            t_e2 += e2_h
            t_m2 += m2_h
            t_cert += cert_n
            t_rem63 += rem_63
            t_rem255 += rem_255
            t_mpfr += mpfr_h
        return {
            "n17_source": n17_key,
            "by_n": by_n,
            "totals": {
                "estimated_total_e2_survivors": round(t_surv, 1),
                "overall_certified_rate_pf255": round(t_cert / t_surv, 6),
                "estimated_residual_pf63": round(t_rem63, 1),
                "estimated_residual_pf255": round(t_rem255, 1),
                "overall_residual_reduction_pct": round(100.0 * (t_rem63 - t_rem255) / t_rem63, 2),
                "e2_enum_cpu_hours": round(t_e2, 2),
                "m2_pf255_cpu_hours": round(t_m2, 2),
                "strict_mpfr_verify_cpu_hours": round(t_mpfr, 2),
            },
        }

    total_m7a_cpu_sec = pilot_cpu_sec + float(track_c["total_cpu_sec"])
    report = {
        "mission": "tammes-17-M7a",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
        },
        "compute_accounting": {
            "track_c_paired_baseline_cpu_sec": round(float(track_c["total_cpu_sec"]), 2),
            "track_e_pilot_and_unseen_holdout_cpu_sec": round(pilot_cpu_sec, 2),
            "total_m7a_observed_cpu_sec": round(total_m7a_cpu_sec, 2),
            "total_m7a_observed_cpu_hours": round(total_m7a_cpu_sec / 3600.0, 4),
            "pilot_wall_sec": round(time.perf_counter() - t_all, 2),
            "budget_cap_cpu_hours": BUDGET_CAP_CPU_HOURS,
            "within_budget": (total_m7a_cpu_sec / 3600.0) <= BUDGET_CAP_CPU_HOURS,
        },
        "track_c_p3_repair_summary": {
            "total_graphs_audited": sum(
                track_c["strata"][s]["variants"]["fixed_pf63_repaired"]["total_input"]
                for s in track_c["strata"]
            ),
            "total_revoked_refutations": sum(
                track_c["strata"][s]["p3_fix_graph_level_diff"]["revoked_refutations"]
                for s in track_c["strata"]
            ),
            "total_newly_refuted": sum(
                track_c["strata"][s]["p3_fix_graph_level_diff"]["newly_refuted"]
                for s in track_c["strata"]
            ),
            "repaired_mpfr_passed": sum(
                track_c["strata"][s]["variants"]["fixed_pf63_repaired"]["strict_mpfr_verification"]["passed"]
                for s in track_c["strata"]
            ),
            "repaired_mpfr_total": sum(
                track_c["strata"][s]["variants"]["fixed_pf63_repaired"]["strict_mpfr_verification"]["total_checked"]
                for s in track_c["strata"]
            ),
            "by_stratum": {
                s: track_c["strata"][s]["p3_fix_graph_level_diff"] for s in track_c["strata"]
            },
        },
        "mpfr_128bit_lemma_proofs": lemmas,
        "positive_controls_pf255": pos_controls,
        "n17_dev_residual_ablation": ablation,
        "strata_evaluation": strata_eval,
        "full_space_projections_m7a": {
            "using_n17_dev_sample": build_proj("n17_dev_sample"),
            "using_n17_m6f_holdout": build_proj("n17_holdout_sample"),
            "using_n17_unseen_holdout_m7a": build_proj("n17_unseen_holdout_m7a"),
        },
    }

    out_path = RESULTS_DIR / "m7a_residual_pilot.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[M7a Pilot] Wrote {out_path}", flush=True)
    print(
        f"[M7a Pilot] Total M7a compute: {total_m7a_cpu_sec/3600.0:.4f} CPU-h "
        f"(cap {BUDGET_CAP_CPU_HOURS:.1f} CPU-h), wall={time.perf_counter()-t_all:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
