#!/usr/bin/env python3
"""Track G: Full M7b Certified Residual Closure Pilot & Brand-New Unseen N=17 Holdout.

Executes and records into `results/m7b_residual_pilot.json` (preserving M6f & M7a
results untouched):
1. 128-bit MPFR proof of Track D rattler lemma (`cap(6-gon) <= 1` + disjoint-cap LB).
2. Track C positive controls on ALL 36 convex-at-X_D Danzer spanning subgraphs
   (`build/danzer_36_convex.pc`): 0/36 false refutations under `pf=511` (`--danzer-ball` OFF).
3. Track B 4-way ablation on fixed stratified 500-graph `n=17` dev residual benchmark
   (`build/m7b_residual_corpus_v2/n17_dev_pf255_stratified_500.pc`) + 100% MPFR verification.
4. Paired M7b (`m2-v3.0`, `pf=511`, `max_bnb_nodes=1024`, `max_depth=22`, `max_graph_ms=50`)
   evaluation on ALL 7 Track A `pf=255` residual strata (`n13_full`, `n14_full`, `n15_sample`,
   `n16_sample`, `n17_dev_sample`, `n17_holdout_sample`, `n17_unseen_holdout_m7a`) with
   100% independent 128-bit MPFR + exact GMP `mpq_t` verification of every emitted certificate.
5. Brand-new disjoint `n=17` unseen holdout (`n17_unseen_holdout_m7b`: 10 fresh shards
   `125, 1125, ..., 9125 / 10000`) generated via `plantri_m6 -p -f7 17 | independent_class_filter_m6_fast`,
   evaluated under M7a (`pf=255`) and M7b (`pf=511`) with 100% MPFR verification of all M7b certs.
6. Full-space projections (remaining residuals & total CPU-hours) and compute accounting.
"""

from __future__ import annotations

import concurrent.futures
import json
import math
import os
import platform
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
CORPUS_V2_DIR = BUILD_DIR / "m7b_residual_corpus_v2"
UNSEEN_M7B_DIR = BUILD_DIR / "m7b_unseen_cache"
CERT_DIR = BUILD_DIR / "m7b_pilot_certs"
CHUNK_DIR = BUILD_DIR / "m7b_pilot_chunks"

PLANTRI_BIN = BUILD_DIR / "plantri_m6"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_V2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
SOLVER_V3_BIN = BUILD_DIR / "m7b_residual_solver"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

PLANAR_HEADER = b">>planar_code<<"
WORKERS = 10
BUDGET_CAP_CPU_HOURS = 10.0

UNSEEN_M7B_SHARDS = [125 + i * 1000 for i in range(10)]

STRATA_V2 = [
    ("n13_full", 13, 1),
    ("n14_full", 14, 20),
    ("n15_sample", 15, 200),
    ("n16_sample", 16, 1000),
    ("n17_dev_sample", 17, 10000),
    ("n17_holdout_sample", 17, 10000),
    ("n17_unseen_holdout_m7a", 17, 10000),
]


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


def run_solver_chunk(
    pc_bytes: bytes,
    cert_path: Path,
    poly_flags: int = 511,
    max_bnb_nodes: int = 1024,
    max_depth: int = 22,
    max_graph_ms: int = 50,
    extra_args: List[str] | None = None,
) -> dict:
    cmd = [
        str(SOLVER_V3_BIN),
        "--poly-flags", str(poly_flags),
        "--max-bnb-nodes", str(max_bnb_nodes),
        "--max-depth", str(max_depth),
        "--max-graph-ms", str(max_graph_ms),
        "--certs-out", str(cert_path),
    ]
    if extra_args:
        cmd.extend(extra_args)
    proc = subprocess.run(cmd, input=pc_bytes, capture_output=True, check=True)
    res = json.loads(proc.stdout.decode("utf-8"))
    if res.get("error", 0) != 0 or (res["certified_closed"] + res["unresolved"] != res["total_input"]):
        raise RuntimeError(f"Conservation/error failure: {res}")
    return res


def run_mpfr_verify_parallel(cert_paths: List[Path]) -> Tuple[dict, float]:
    non_empty = [p for p in cert_paths if p.exists() and p.stat().st_size > 0]
    if not non_empty:
        return {
            "verifier": "strict_mpfr_128bit_and_exact_gmp_mpq",
            "total_checked": 0,
            "passed": 0,
            "failed": 0,
            "pass_rate": 1.0,
            "total_verify_ms": 0.0,
            "mean_ms_per_cert": 0.0,
            "by_stage": {},
        }, 0.0

    def _v(p: Path) -> dict:
        proc = subprocess.run([str(VERIFIER_BIN), str(p)], capture_output=True, check=True)
        return json.loads(proc.stdout.decode("utf-8"))

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(non_empty))) as ex:
        vlist = list(ex.map(_v, non_empty))

    tot = sum(v["total_checked"] for v in vlist)
    passed = sum(v["passed"] for v in vlist)
    failed = sum(v["failed"] for v in vlist)
    tms = sum(float(v["total_verify_ms"]) for v in vlist)
    by_stage: Dict[str, dict] = {}
    for v in vlist:
        for st, info in v.get("by_stage", {}).items():
            cur = by_stage.setdefault(st, {"total": 0, "passed": 0, "failed": 0, "time_ms": 0.0})
            cur["total"] += info["total"]
            cur["passed"] += info["passed"]
            cur["failed"] += info["failed"]
            cur["time_ms"] += float(info["time_ms"])
    for st, cur in by_stage.items():
        cur["time_ms"] = round(cur["time_ms"], 3)
        cur["mean_ms"] = round(cur["time_ms"] / cur["total"], 4) if cur["total"] else 0.0
    if failed != 0:
        raise RuntimeError(f"HARD STOP: MPFR verification failed! failed={failed}, by_stage={by_stage}")
    return {
        "verifier": "strict_mpfr_128bit_and_exact_gmp_mpq",
        "total_checked": tot,
        "passed": passed,
        "failed": failed,
        "pass_rate": round(passed / tot, 6) if tot else 1.0,
        "total_verify_ms": round(tms, 3),
        "mean_ms_per_cert": round(tms / tot, 4) if tot else 0.0,
        "by_stage": by_stage,
    }, tms / 1000.0


def run_solver_on_pc_parallel(
    label: str,
    pc_path: Path,
    poly_flags: int = 511,
    max_bnb_nodes: int = 1024,
    max_depth: int = 22,
    max_graph_ms: int = 50,
    extra_args: List[str] | None = None,
) -> Tuple[dict, float]:
    recs = split_pc_records(pc_path)
    n_rec = len(recs)
    n_chunks = min(WORKERS, max(1, (n_rec + 49) // 50))
    chunks: List[bytes] = []
    cert_paths: List[Path] = []
    for c in range(n_chunks):
        sub = recs[c::n_chunks]
        if not sub:
            continue
        chunks.append(PLANAR_HEADER + b"".join(sub))
        cert_paths.append(CERT_DIR / f"{label}_c{c}.jsonl")

    def _w(i: int) -> dict:
        return run_solver_chunk(
            chunks[i], cert_paths[i],
            poly_flags=poly_flags,
            max_bnb_nodes=max_bnb_nodes,
            max_depth=max_depth,
            max_graph_ms=max_graph_ms,
            extra_args=extra_args,
        )

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(chunks))) as ex:
        rlist = list(ex.map(_w, range(len(chunks))))

    tot_in = sum(r["total_input"] for r in rlist)
    closed = sum(r["certified_closed"] for r in rlist)
    unres = sum(r["unresolved"] for r in rlist)
    errs = sum(r["error"] for r in rlist)
    s0 = sum(r["stages"]["S0_rattler_cap"] for r in rlist)
    s1 = sum(r["stages"]["S1_angle_lp"] for r in rlist)
    s2 = sum(r["stages"]["S2_interval_prop"] for r in rlist)
    s3r = sum(r["stages"]["S3_rigid_3d_ia"] for r in rlist)
    s3t = sum(r["stages"]["S3_tree_3d_ia"] for r in rlist)
    s3d = sum(r["stages"]["S3_danzer_ball_tree"] for r in rlist)
    bnb_nodes = sum(r["total_bnb_nodes"] for r in rlist)
    lp_leaves = sum(r["total_lp_leaves"] for r in rlist)
    danzer_leaves = sum(r["total_danzer_leaves"] for r in rlist)
    solver_cpu = sum(float(r["cpu_sec"]) for r in rlist)
    cert_bytes = sum(p.stat().st_size for p in cert_paths if p.exists())

    mpfr, verify_cpu = run_mpfr_verify_parallel(cert_paths)
    if mpfr["total_checked"] != closed:
        raise RuntimeError(f"Cert count mismatch on {label}: closed={closed}, checked={mpfr['total_checked']}")

    rem = tot_in - closed
    out = {
        "input_pf255_residuals": tot_in,
        "outcomes": {"certified_closed": closed, "unresolved": unres, "error": errs},
        "newly_closed": closed,
        "remaining_residuals": rem,
        "residual_reduction_pct": round(100.0 * closed / tot_in, 2) if tot_in else 0.0,
        "stages": {
            "S0_rattler_cap": s0,
            "S1_angle_lp": s1,
            "S2_interval_prop": s2,
            "S3_rigid": s3r,
            "S3_tree": s3t,
            "S3_danzer_ball": s3d,
            "S3_total_bnb_nodes": bnb_nodes,
            "S3_total_lp_leaves": lp_leaves,
            "S3_total_danzer_leaves": danzer_leaves,
        },
        "solver_cpu_sec": round(solver_cpu, 4),
        "mean_ms_per_residual": round(1000.0 * solver_cpu / tot_in, 3) if tot_in else 0.0,
        "certs_written": closed,
        "mean_bytes_per_cert": round(cert_bytes / closed, 1) if closed else 0.0,
        "strict_mpfr_verification": mpfr,
    }
    return out, solver_cpu + verify_cpu


def ensure_unseen_m7b_shard(res_idx: int, mod: int = 10000) -> dict:
    pc_path = UNSEEN_M7B_DIR / f"n17_unseen_m7b_r{res_idx}_m{mod}.pc"
    meta_path = UNSEEN_M7B_DIR / f"n17_unseen_m7b_r{res_idx}_m{mod}.meta.json"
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
        raise RuntimeError(f"Unseen M7b E2 generation failed on {res_idx}/{mod}")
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


def main() -> int:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    CHUNK_DIR.mkdir(parents=True, exist_ok=True)
    UNSEEN_M7B_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    t_all = time.perf_counter()
    total_cpu_sec = 0.0

    # 1. Track D 128-bit MPFR rattler lemma proof
    print("[M7b Pilot] 1. Running 128-bit MPFR rattler lemma proof...", flush=True)
    vproc = subprocess.run([str(VERIFIER_BIN), "--verify-rattler-lemmas"], capture_output=True, check=True)
    rattler_lemma = json.loads(vproc.stdout.decode("utf-8"))
    if not rattler_lemma.get("cap_6gon_le_1_proved"):
        raise RuntimeError(f"HARD STOP: Rattler lemma proof failed: {rattler_lemma}")
    total_cpu_sec += float(rattler_lemma["elapsed_ms"]) / 1000.0
    print(f"  cap(6-gon)<=1 proved={rattler_lemma['cap_6gon_le_1_proved']} min_margin={rattler_lemma['min_perimeter_margin_rad']} rad", flush=True)

    # 2. Track C Positive Control: all 36 convex-at-X_D Danzer spanning subgraphs
    print("[M7b Pilot] 2. Testing all 36 convex-at-X_D Danzer spanning subgraphs under pf=511...", flush=True)
    danzer_36_pc = BUILD_DIR / "danzer_36_convex.pc"
    d_cert = CERT_DIR / "danzer_36_ctrl.jsonl"
    d_res = run_solver_chunk(
        danzer_36_pc.read_bytes(), d_cert,
        poly_flags=511, max_bnb_nodes=1024, max_depth=22, max_graph_ms=50,
    )
    total_cpu_sec += float(d_res["cpu_sec"])
    if d_res["certified_closed"] != 0:
        raise RuntimeError(f"HARD STOP: Danzer convex spanning subgraph falsely refuted! {d_res}")
    pos_controls = {
        "danzer_36_convex_subgraphs_pf511": {
            "tested": d_res["total_input"],
            "certified_closed": d_res["certified_closed"],
            "unresolved": d_res["unresolved"],
            "error": d_res["error"],
            "cpu_sec": round(float(d_res["cpu_sec"]), 4),
        }
    }
    print(f"  Danzer 36 convex subgraphs: refuted=0/36 (PASS)", flush=True)

    # 3. Track B 4-Way Ablation on fixed stratified 500-graph n=17 dev residual benchmark
    print("[M7b Pilot] 3. Running Track B 4-way ablation on n17_dev_pf255_stratified_500.pc...", flush=True)
    strat500_pc = CORPUS_V2_DIR / "n17_dev_pf255_stratified_500.pc"
    ablation_configs = [
        ("1_baseline_128n_d14", 255, 128, 14, ["--no-opt-seed", "--no-feedback", "--no-lp-leaf"]),
        ("2_cap_only_1024n_d22", 255, 1024, 22, ["--no-opt-seed", "--no-feedback", "--no-lp-leaf"]),
        ("3_opt_seed_feedback_1024n_d22", 255, 1024, 22, ["--no-lp-leaf"]),
        ("4_combined_lp_leaf_1024n_d22", 511, 1024, 22, []),
    ]
    ablation_out = {}
    for aname, pf, nodes, depth, ex_args in ablation_configs:
        res, c = run_solver_on_pc_parallel(
            f"ablation_{aname}", strat500_pc,
            poly_flags=pf, max_bnb_nodes=nodes, max_depth=depth, max_graph_ms=50, extra_args=ex_args,
        )
        total_cpu_sec += c
        ablation_out[aname] = res
        print(
            f"  {aname}: closed={res['newly_closed']}/{res['input_pf255_residuals']} "
            f"({res['residual_reduction_pct']:.1f}%) | lp_leaves={res['stages']['S3_total_lp_leaves']} | "
            f"MPFR={res['strict_mpfr_verification']['passed']}/{res['strict_mpfr_verification']['total_checked']} PASS",
            flush=True,
        )

    # 4. Full paired evaluation across all 7 Track A pf=255 residual strata
    print("[M7b Pilot] 4. Running m7b_residual_solver (pf=511) across all 7 Track A residual strata...", flush=True)
    manifest_v2 = json.loads((RESULTS_DIR / "m7b_residual_corpus_v2_manifest.json").read_text(encoding="utf-8"))
    strata_eval = {}
    for stratum, n, mod in STRATA_V2:
        pc_path = CORPUS_V2_DIR / f"{stratum}_pf255_residuals.pc"
        res, c = run_solver_on_pc_parallel(f"stratum_{stratum}", pc_path)
        total_cpu_sec += c
        s_in = manifest_v2["strata"][stratum]["total_input"]
        s_res_255 = manifest_v2["strata"][stratum]["total_residuals_pf255"]
        s_rem_m7b = res["remaining_residuals"]
        cert_rate_255 = (s_in - s_res_255) / s_in if s_in else 0.0
        cert_rate_m7b = (s_in - s_rem_m7b) / s_in if s_in else 0.0
        print(
            f"  {stratum} (E2={s_in}, pf255_res={s_res_255}): "
            f"m7b_closed={res['newly_closed']} (-{res['residual_reduction_pct']:.2f}% resid, rem={s_rem_m7b}) | "
            f"S0={res['stages']['S0_rattler_cap']} S1={res['stages']['S1_angle_lp']} S3t={res['stages']['S3_tree']} | "
            f"MPFR={res['strict_mpfr_verification']['passed']}/{res['strict_mpfr_verification']['total_checked']} PASS | "
            f"overall={cert_rate_255*100:.2f}% -> {cert_rate_m7b*100:.2f}%",
            flush=True,
        )
        strata_eval[stratum] = {
            "n": n,
            "k": 17 - n,
            "mod": mod,
            "total_e2_input": s_in,
            "pf255_residuals": s_res_255,
            "pf255_certified_rate": round(cert_rate_255, 6),
            "m7b_pf511_closure": res,
            "m7b_overall_certified_rate": round(cert_rate_m7b, 6),
            "m7b_overall_residual_rate": round(s_rem_m7b / s_in, 6) if s_in else 0.0,
        }

    # 5. Brand-new disjoint n=17 unseen holdout (125, 1125, ..., 9125 / 10000)
    print("[M7b Pilot] 5. Generating & evaluating BRAND-NEW unseen n=17 holdout (125,1125..9125/10000)...", flush=True)
    t_un = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as ex:
        un_metas = list(ex.map(lambda r: ensure_unseen_m7b_shard(r, 10000), UNSEEN_M7B_SHARDS))
    un_metas.sort(key=lambda m: m["res"])
    un_gen_cpu = sum(m["gen_cpu_sec"] for m in un_metas)
    total_cpu_sec += un_gen_cpu
    print(f"  Unseen M7b E2 generation done in {time.perf_counter()-t_un:.1f}s wall (E2 CPU={un_gen_cpu:.1f}s)", flush=True)

    # Extract M7a pf=255 residuals on the brand-new unseen holdout
    def _run_m7a_unseen(m: dict) -> Tuple[dict, List[bytes]]:
        r = m["res"]
        pref = UNSEEN_M7B_DIR / f"unseen_m7b_pf255_r{r}"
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
        m7a_un_out = list(ex.map(_run_m7a_unseen, un_metas))
    un_e2_in = sum(x[0]["total_input"] for x in m7a_un_out)
    un_m7a_cpu = sum(float(x[0]["cpu_sec"]) for x in m7a_un_out)
    total_cpu_sec += un_m7a_cpu
    un_resid_bytes = PLANAR_HEADER + b"".join(b for x in m7a_un_out for b in x[1])
    un_resid_pc = UNSEEN_M7B_DIR / "n17_unseen_holdout_m7b_pf255_residuals.pc"
    un_resid_pc.write_bytes(un_resid_bytes)
    un_resid_cnt = sum(len(x[1]) for x in m7a_un_out)

    un_m7b_res, un_m7b_cpu = run_solver_on_pc_parallel("stratum_n17_unseen_holdout_m7b", un_resid_pc)
    total_cpu_sec += un_m7b_cpu
    un_rem = un_m7b_res["remaining_residuals"]
    un_cert_255 = (un_e2_in - un_resid_cnt) / un_e2_in if un_e2_in else 0.0
    un_cert_m7b = (un_e2_in - un_rem) / un_e2_in if un_e2_in else 0.0
    print(
        f"  n17_unseen_holdout_m7b (E2={un_e2_in}, pf255_res={un_resid_cnt}): "
        f"m7b_closed={un_m7b_res['newly_closed']} (-{un_m7b_res['residual_reduction_pct']:.2f}% resid, rem={un_rem}) | "
        f"MPFR={un_m7b_res['strict_mpfr_verification']['passed']}/{un_m7b_res['strict_mpfr_verification']['total_checked']} PASS | "
        f"overall={un_cert_255*100:.2f}% -> {un_cert_m7b*100:.2f}%",
        flush=True,
    )
    strata_eval["n17_unseen_holdout_m7b"] = {
        "n": 17,
        "k": 0,
        "mod": 10000,
        "shards": UNSEEN_M7B_SHARDS,
        "gen_cpu_sec": round(un_gen_cpu, 4),
        "m7a_pf255_cpu_sec": round(un_m7a_cpu, 4),
        "total_e2_input": un_e2_in,
        "pf255_residuals": un_resid_cnt,
        "pf255_certified_rate": round(un_cert_255, 6),
        "m7b_pf511_closure": un_m7b_res,
        "m7b_overall_certified_rate": round(un_cert_m7b, 6),
        "m7b_overall_residual_rate": round(un_rem / un_e2_in, 6) if un_e2_in else 0.0,
    }

    # 6. Full-space projections (M6d E2 + M7a pf=255 + M7b pf=511 second-pass)
    m6d = json.loads((RESULTS_DIR / "m6d_scaling_pilot.json").read_text(encoding="utf-8"))
    m7a = json.loads((RESULTS_DIR / "m7a_residual_pilot.json").read_text(encoding="utf-8"))
    m7a_proj = m7a["full_space_projections_m7a"]["using_n17_unseen_holdout_m7a"]["by_n"]

    def build_proj(n17_key: str) -> dict:
        kmap = {13: "n13_full", 14: "n14_full", 15: "n15_sample", 16: "n16_sample", 17: n17_key}
        by_n = {}
        t_surv = t_e2 = t_m2_p1 = t_m7b_p2 = t_rem255 = t_rem_m7b = t_mpfr_p2 = 0.0
        for n in (13, 14, 15, 16, 17):
            s = strata_eval[kmap[n]]
            base = m7a_proj[str(n)]
            surv = float(base["estimated_e2_survivors"])
            e2_h = float(base["e2_enum_cpu_hours"])
            m2_p1_h = float(base["m2_pf255_cpu_hours"])
            rem_255 = surv * (1.0 - s["pf255_certified_rate"])
            rem_m7b = surv * s["m7b_overall_residual_rate"]
            p2_h = rem_255 * (s["m7b_pf511_closure"]["mean_ms_per_residual"] / 1000.0) / 3600.0
            closed_n = rem_255 - rem_m7b
            mpfr_p2_h = closed_n * (s["m7b_pf511_closure"]["strict_mpfr_verification"]["mean_ms_per_cert"] / 1000.0) / 3600.0
            by_n[str(n)] = {
                "estimated_e2_survivors": round(surv, 1),
                "e2_enum_cpu_hours": round(e2_h, 4),
                "m7a_pass1_cpu_hours": round(m2_p1_h, 4),
                "m7b_pass2_cpu_hours": round(p2_h, 4),
                "m7b_pass2_mpfr_verify_cpu_hours": round(mpfr_p2_h, 4),
                "estimated_residual_pf255": round(rem_255, 1),
                "estimated_residual_m7b": round(rem_m7b, 1),
                "residual_reduction_pct": round(100.0 * (rem_255 - rem_m7b) / rem_255, 2) if rem_255 > 0 else 0.0,
            }
            t_surv += surv
            t_e2 += e2_h
            t_m2_p1 += m2_p1_h
            t_m7b_p2 += p2_h
            t_rem255 += rem_255
            t_rem_m7b += rem_m7b
            t_mpfr_p2 += mpfr_p2_h
        return {
            "n17_source": n17_key,
            "by_n": by_n,
            "totals": {
                "estimated_total_e2_survivors": round(t_surv, 1),
                "estimated_residual_pf255": round(t_rem255, 1),
                "estimated_residual_m7b": round(t_rem_m7b, 1),
                "overall_residual_reduction_pct": round(100.0 * (t_rem255 - t_rem_m7b) / t_rem255, 2),
                "overall_certified_rate_m7b": round((t_surv - t_rem_m7b) / t_surv, 6),
                "e2_enum_cpu_hours": round(t_e2, 2),
                "m7a_pass1_cpu_hours": round(t_m2_p1, 2),
                "m7b_pass2_cpu_hours": round(t_m7b_p2, 2),
                "m7b_pass2_mpfr_verify_cpu_hours": round(t_mpfr_p2, 2),
                "total_solver_cpu_hours_e2_plus_p1_plus_p2": round(t_e2 + t_m2_p1 + t_m7b_p2, 2),
            },
        }

    # Aggregate verified certificate count across all 8 strata
    tot_certs_verified = sum(
        strata_eval[k]["m7b_pf511_closure"]["strict_mpfr_verification"]["passed"]
        for k in strata_eval
    )
    tot_certs_checked = sum(
        strata_eval[k]["m7b_pf511_closure"]["strict_mpfr_verification"]["total_checked"]
        for k in strata_eval
    )

    track_a_cpu = float(manifest_v2["compute_accounting"]["cpu_sec"])
    grand_cpu_sec = total_cpu_sec + track_a_cpu
    report = {
        "mission": "tammes-17-M7b",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
        },
        "compute_accounting": {
            "track_a_corpus_v2_cpu_sec": round(track_a_cpu, 2),
            "track_g_pilot_and_unseen_holdout_cpu_sec": round(total_cpu_sec, 2),
            "total_m7b_observed_cpu_sec": round(grand_cpu_sec, 2),
            "total_m7b_observed_cpu_hours": round(grand_cpu_sec / 3600.0, 4),
            "pilot_wall_sec": round(time.perf_counter() - t_all, 2),
            "budget_cap_cpu_hours": BUDGET_CAP_CPU_HOURS,
            "within_budget": (grand_cpu_sec / 3600.0) <= BUDGET_CAP_CPU_HOURS,
        },
        "mpfr_128bit_rattler_lemma_proof": rattler_lemma,
        "positive_controls_pf511": pos_controls,
        "track_b_4way_ablation_n17_stratified_500": ablation_out,
        "strata_evaluation": strata_eval,
        "all_strata_mpfr_summary": {
            "total_m7b_certs_checked": tot_certs_checked,
            "total_m7b_certs_passed": tot_certs_verified,
            "pass_rate": round(tot_certs_verified / tot_certs_checked, 6) if tot_certs_checked else 1.0,
        },
        "full_space_projections_m7b": {
            "using_n17_dev_sample": build_proj("n17_dev_sample"),
            "using_n17_unseen_holdout_m7a": build_proj("n17_unseen_holdout_m7a"),
            "using_n17_unseen_holdout_m7b": build_proj("n17_unseen_holdout_m7b"),
        },
    }
    out_path = RESULTS_DIR / "m7b_residual_pilot.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[M7b Pilot] Wrote {out_path}", flush=True)
    print(
        f"[M7b Pilot] ALL strata MPFR verified: {tot_certs_verified}/{tot_certs_checked} PASS | "
        f"Total M7b compute: {grand_cpu_sec/3600.0:.4f} CPU-h (cap {BUDGET_CAP_CPU_HOURS:.1f} CPU-h), "
        f"wall={time.perf_counter()-t_all:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
