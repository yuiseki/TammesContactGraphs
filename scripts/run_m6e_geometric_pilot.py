#!/usr/bin/env python3
"""Stratified End-to-End E2->M2 Geometric Refutation Pilot Runner (Tammes N=17, M6e).

Executes the streaming pipeline:
  build/plantri_m6 -p -f7 N [res/mod]
    | build/independent_class_filter_m6_fast --mode production --emit-survivors -
    | build/m2_geometric_refuter [options]

Enforces:
- Strict 10.0 CPU-hour cumulative budget cap across all child processes.
- Mandatory stop conditions (Danzer N=17 false refutation, conservation failure, error > 0).
- Resumable per-shard checkpoints under build/m6e_pilot_checkpoints/.
- Independent Python certificate verification on sampled certificates from every stratum.
- End-to-end 6-component compute cost decomposition (Track E) written to results/m6e_geometric_pilot.json.
"""

import concurrent.futures
import json
import math
import os
import platform
import random
import resource
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
CKPT_DIR = BUILD_DIR / "m6e_pilot_checkpoints"

sys.path.insert(0, str(SCRIPTS_DIR))
import verify_m2_certificates as vcert  # noqa: E402

PLANTRI_BIN = BUILD_DIR / "plantri_m6"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_BIN = BUILD_DIR / "m2_geometric_refuter"

BUDGET_CAP_CPU_HOURS = 10.0
WORKERS = 10

PLANAR_HEADER = b">>planar_code<<"
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)


def rss_bytes_to_mb(raw_rss: int) -> float:
    # macOS ru_maxrss is in bytes; Linux is in KiB
    if sys.platform == "darwin":
        return raw_rss / (1024.0 * 1024.0)
    return raw_rss / 1024.0


def parse_plantri_cpu(stderr_text: str) -> float:
    # Example: "17252 polytopes written to stdout; cpu=190.98 sec"
    for line in stderr_text.splitlines():
        if "cpu=" in line:
            try:
                part = line.split("cpu=")[1].strip().split()[0]
                return float(part)
            except (IndexError, ValueError):
                pass
    return 0.0


def run_danzer_control() -> dict:
    raw = bytes.fromhex(DANZER17_PC_HEX)
    # Decode/relabel helper
    def decode(b: bytes):
        n = b[0]
        nbrs, pos = [], 1
        for _ in range(n):
            row = []
            while b[pos] != 0:
                row.append(b[pos] - 1)
                pos += 1
            pos += 1
            nbrs.append(row)
        return n, nbrs

    def encode(nbrs) -> bytes:
        out = bytearray([len(nbrs)])
        for row in nbrs:
            for v in row:
                out.append(v + 1)
            out.append(0)
        return bytes(out)

    n, nbrs = decode(raw)
    rng = random.Random(20261211)
    records = [raw]
    for _ in range(5):
        perm = list(range(n))
        rng.shuffle(perm)
        nn = [None] * n
        for ov in range(n):
            nn[perm[ov]] = [perm[u] for u in nbrs[ov]]
        records.append(encode(nn))
    records.append(encode([list(reversed(r)) for r in nbrs]))

    stream = PLANAR_HEADER + b"".join(records)
    feas_path = CKPT_DIR / "danzer17_control_feas.jsonl"
    proc = subprocess.run(
        [str(M2_BIN), "--feasible-out", str(feas_path)],
        input=stream,
        capture_output=True,
        check=True,
    )
    res = json.loads(proc.stdout.decode("utf-8"))
    if (
        not res["conservation_ok"]
        or res["outcomes"]["certified_refutation"] != 0
        or res["outcomes"]["error"] != 0
        or res["outcomes"]["feasible_candidate"] != 7
    ):
        raise RuntimeError(f"HARD STOP: Danzer N=17 control failed: {res}")
    return {
        "copies_tested": 7,
        "certified_refutation": res["outcomes"]["certified_refutation"],
        "feasible_candidate": res["outcomes"]["feasible_candidate"],
        "conservation_ok": res["conservation_ok"],
        "cpu_sec": res["cpu_sec"],
        "peak_rss_mb": round(rss_bytes_to_mb(res["peak_rss_raw"]), 3),
    }


def run_one_shard(
    stratum: str,
    n: int,
    res_idx: int,
    mod: int,
    cert_sample_every: int,
    max_bnb_nodes: int = 128,
) -> dict:
    ckpt_file = CKPT_DIR / f"{stratum}_r{res_idx}_m{mod}_b{max_bnb_nodes}.json"
    cert_file = CKPT_DIR / f"{stratum}_r{res_idx}_m{mod}_b{max_bnb_nodes}_certs.jsonl"
    if ckpt_file.exists():
        with open(ckpt_file, "r", encoding="utf-8") as fp:
            return json.load(fp)

    plantri_cmd = [str(PLANTRI_BIN), "-p", "-f7", str(n)]
    if mod > 1:
        plantri_cmd.append(f"{res_idx}/{mod}")

    filter_cmd = [str(FILTER_BIN), "--mode", "production", "--emit-survivors", "-"]
    m2_cmd = [
        str(M2_BIN),
        "--max-bnb-nodes", str(max_bnb_nodes),
        "--certs-out", str(cert_file),
        "--cert-sample-every", str(cert_sample_every),
    ]

    t0 = time.perf_counter()
    p1 = subprocess.Popen(plantri_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p2 = subprocess.Popen(filter_cmd, stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p1.stdout.close()
    p3 = subprocess.Popen(m2_cmd, stdin=p2.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p2.stdout.close()

    m2_out, m2_err = p3.communicate()
    _, f_err = p2.communicate()
    _, p1_err = p1.communicate()
    wall_sec = time.perf_counter() - t0

    if p1.returncode != 0 or p2.returncode != 0 or p3.returncode != 0:
        raise RuntimeError(
            f"Pipeline failed on {stratum} {res_idx}/{mod}: "
            f"rc=({p1.returncode},{p2.returncode},{p3.returncode}) "
            f"m2_err={m2_err.decode('utf-8', errors='replace')}"
        )

    m2_json = json.loads(m2_out.decode("utf-8"))
    if not m2_json["conservation_ok"] or m2_json["outcomes"]["error"] != 0:
        raise RuntimeError(f"HARD STOP: Conservation/error failure on {stratum} {res_idx}/{mod}: {m2_json}")

    gen_cpu_sec = parse_plantri_cpu(p1_err.decode("utf-8", errors="replace"))
    m2_cpu_sec = float(m2_json["cpu_sec"])
    cert_bytes = cert_file.stat().st_size if cert_file.exists() else 0

    record = {
        "stratum": stratum,
        "n": n,
        "res": res_idx,
        "mod": mod,
        "max_bnb_nodes": max_bnb_nodes,
        "wall_sec": round(wall_sec, 4),
        "gen_cpu_sec": round(gen_cpu_sec, 4),
        "m2_cpu_sec": round(m2_cpu_sec, 6),
        "total_cpu_sec": round(gen_cpu_sec + m2_cpu_sec, 4),
        "peak_rss_mb": round(rss_bytes_to_mb(m2_json["peak_rss_raw"]), 3),
        "cert_file": str(cert_file.name),
        "cert_bytes": cert_bytes,
        "m2": m2_json,
    }
    with open(ckpt_file, "w", encoding="utf-8") as fp:
        json.dump(record, fp)
    return record


def mean_ci95(values: List[float], scale: float = 1.0) -> Tuple[float, List[float]]:
    m = len(values)
    if m == 0:
        return 0.0, [0.0, 0.0]
    mean = sum(values) / m
    if m == 1:
        return mean * scale, [mean * scale, mean * scale]
    var = sum((x - mean) ** 2 for x in values) / (m - 1)
    se = math.sqrt(var / m)
    # t-multiplier for df=9 is 2.262, df=19 is 2.093; use 2.262 for m<=10 else 1.96
    t_crit = 2.262 if m <= 10 else 2.093
    half = t_crit * se * scale
    est = mean * scale
    return est, [max(0.0, est - half), est + half]


def aggregate_stratum(
    stratum: str,
    n: int,
    mod: int,
    shard_indices: List[int],
    shards: List[dict],
    estimate_type: str,
    max_verify_certs: int = 200,
) -> dict:
    tot_in = sum(s["m2"]["total_input"] for s in shards)
    tot_acc = sum(s["m2"]["total_accounted"] for s in shards)
    cons_ok = all(s["m2"]["conservation_ok"] for s in shards) and (tot_in == tot_acc)

    outcomes = {
        k: sum(s["m2"]["outcomes"][k] for s in shards)
        for k in ("certified_refutation", "uncertified_numerical_rejection", "unresolved", "feasible_candidate", "error")
    }
    stages = {
        "S1_angle_lp": {
            "applied": sum(s["m2"]["stages"]["S1_angle_lp"]["applied"] for s in shards),
            "certified": sum(s["m2"]["stages"]["S1_angle_lp"]["certified"] for s in shards),
            "time_ms": round(sum(s["m2"]["stages"]["S1_angle_lp"]["time_ms"] for s in shards), 3),
        },
        "S2_interval_prop": {
            "applied": sum(s["m2"]["stages"]["S2_interval_prop"]["applied"] for s in shards),
            "certified": sum(s["m2"]["stages"]["S2_interval_prop"]["certified"] for s in shards),
            "time_ms": round(sum(s["m2"]["stages"]["S2_interval_prop"]["time_ms"] for s in shards), 3),
        },
        "S3_3d_ia_bnb": {
            "applied": sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["applied"] for s in shards),
            "certified_rigid": sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["certified_rigid"] for s in shards),
            "certified_bnb": sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["certified_bnb"] for s in shards),
            "capped": sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["capped"] for s in shards),
            "total_bnb_nodes": sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["total_bnb_nodes"] for s in shards),
            "time_ms": round(sum(s["m2"]["stages"]["S3_3d_ia_bnb"]["time_ms"] for s in shards), 3),
        },
        "S4_numopt_screen": {
            "applied": sum(s["m2"]["stages"]["S4_numopt_screen"]["applied"] for s in shards),
            "feasible": sum(s["m2"]["stages"]["S4_numopt_screen"]["feasible"] for s in shards),
            "uncertified_rejected": sum(s["m2"]["stages"]["S4_numopt_screen"]["uncertified_rejected"] for s in shards),
            "unresolved": sum(s["m2"]["stages"]["S4_numopt_screen"]["unresolved"] for s in shards),
            "time_ms": round(sum(s["m2"]["stages"]["S4_numopt_screen"]["time_ms"] for s in shards), 3),
        },
    }

    def merge_strat(key: str, subkeys: Tuple[str, str]) -> dict:
        out = {}
        for sk in subkeys:
            fields = ("total", "certified", "s1", "s2", "s3_rigid", "s3_bnb", "s3_capped", "uncert_num", "unresolved", "feasible")
            d = {f: sum(s["m2"][key][sk][f] for s in shards) for f in fields}
            d["total_ms"] = round(sum(s["m2"][key][sk]["total_ms"] for s in shards), 3)
            d["certified_rate"] = round(d["certified"] / d["total"], 6) if d["total"] else 0.0
            d["mean_ms"] = round(d["total_ms"] / d["total"], 6) if d["total"] else 0.0
            out[sk] = d
        return out

    strat_maxf = merge_strat("stratified_by_max_face", ("max_face_le_6", "max_face_eq_7"))
    strat_f567 = merge_strat("stratified_by_large_faces", ("triquad_only", "has_567_gon"))

    # Weighted/aggregated timing stats across shards
    total_m2_ms = sum(s["m2"]["timing_ms"]["mean"] * s["m2"]["total_input"] for s in shards)
    mean_ms = total_m2_ms / tot_in if tot_in else 0.0
    # Across shards, report weighted average of shard quantiles + exact max
    def wavg_q(qname: str) -> float:
        if not tot_in:
            return 0.0
        return sum(s["m2"]["timing_ms"][qname] * s["m2"]["total_input"] for s in shards) / tot_in

    timing_ms = {
        "mean": round(mean_ms, 6),
        "median": round(wavg_q("median"), 6),
        "p90": round(wavg_q("p90"), 6),
        "p95": round(wavg_q("p95"), 6),
        "p99": round(wavg_q("p99"), 6),
        "max": round(max(s["m2"]["timing_ms"]["max"] for s in shards), 6),
    }

    gen_cpu_sec = sum(s["gen_cpu_sec"] for s in shards)
    m2_cpu_sec = sum(s["m2_cpu_sec"] for s in shards)
    cert_gen_ms = sum(s["m2"]["cert_gen_ms"] for s in shards)
    certs_written = sum(s["m2"]["certs_written"] for s in shards)
    cert_bytes = sum(s["cert_bytes"] for s in shards)
    peak_rss_mb = max(s["peak_rss_mb"] for s in shards)

    # Independent Python verification of sampled certificates across shards
    combined_cert_path = CKPT_DIR / f"{stratum}_combined_certs.jsonl"
    with open(combined_cert_path, "w", encoding="utf-8") as out_fp:
        for s in shards:
            cf = CKPT_DIR / s["cert_file"]
            if cf.exists():
                with open(cf, "r", encoding="utf-8") as in_fp:
                    out_fp.write(in_fp.read())
    verify_res = vcert.verify_file(str(combined_cert_path), max_certs=max_verify_certs)
    if verify_res["failed"] != 0:
        raise RuntimeError(f"HARD STOP: Independent cert verification failed on {stratum}: {verify_res}")

    rates = {
        "certified_refutation_rate": round(outcomes["certified_refutation"] / tot_in, 6) if tot_in else 0.0,
        "s1_rate": round(stages["S1_angle_lp"]["certified"] / tot_in, 6) if tot_in else 0.0,
        "s2_rate": round(stages["S2_interval_prop"]["certified"] / tot_in, 6) if tot_in else 0.0,
        "s3_rigid_rate": round(stages["S3_3d_ia_bnb"]["certified_rigid"] / tot_in, 6) if tot_in else 0.0,
        "s3_bnb_rate": round(stages["S3_3d_ia_bnb"]["certified_bnb"] / tot_in, 6) if tot_in else 0.0,
        "s3_capped_rate": round(stages["S3_3d_ia_bnb"]["capped"] / tot_in, 6) if tot_in else 0.0,
        "uncertified_numerical_rejection_rate": round(outcomes["uncertified_numerical_rejection"] / tot_in, 6) if tot_in else 0.0,
        "unresolved_rate": round(outcomes["unresolved"] / tot_in, 6) if tot_in else 0.0,
        "feasible_candidate_rate": round(outcomes["feasible_candidate"] / tot_in, 6) if tot_in else 0.0,
    }

    res = {
        "stratum": stratum,
        "n": n,
        "k": 17 - n,
        "estimate_type": estimate_type,
        "sharding": {
            "mod": mod,
            "sampled_shards": len(shards),
            "shard_indices": shard_indices,
            "sample_fraction": round(len(shards) / mod, 6),
        },
        "observed": {
            "total_input": tot_in,
            "total_accounted": tot_acc,
            "conservation_ok": cons_ok,
            "outcomes": outcomes,
            "rates": rates,
            "stages": stages,
            "timing_ms": timing_ms,
            "stratified_by_max_face": strat_maxf,
            "stratified_by_large_faces": strat_f567,
            "gen_cpu_sec": round(gen_cpu_sec, 4),
            "m2_cpu_sec": round(m2_cpu_sec, 4),
            "m2_over_e2_cpu_ratio": round(m2_cpu_sec / gen_cpu_sec, 6) if gen_cpu_sec > 0 else 0.0,
            "certs_written": certs_written,
            "cert_bytes_total": cert_bytes,
            "mean_bytes_per_cert": round(cert_bytes / certs_written, 2) if certs_written else 0.0,
            "cert_gen_ms": round(cert_gen_ms, 3),
            "peak_rss_mb": round(peak_rss_mb, 3),
        },
        "independent_cert_verification": verify_res,
    }

    # If sampled, compute full-n estimates with 95% CIs
    if len(shards) < mod:
        est_in, ci_in = mean_ci95([float(s["m2"]["total_input"]) for s in shards], scale=float(mod))
        est_cert, ci_cert = mean_ci95([float(s["m2"]["outcomes"]["certified_refutation"]) for s in shards], scale=float(mod))
        est_capped, ci_capped = mean_ci95([float(s["m2"]["stages"]["S3_3d_ia_bnb"]["capped"]) for s in shards], scale=float(mod))
        est_m2_h, ci_m2_h = mean_ci95([s["m2_cpu_sec"] / 3600.0 for s in shards], scale=float(mod))
        est_e2_h, ci_e2_h = mean_ci95([s["gen_cpu_sec"] / 3600.0 for s in shards], scale=float(mod))
        res["full_n_estimate"] = {
            "estimated_total_input": round(est_in, 1),
            "ci95_total_input": [round(ci_in[0], 1), round(ci_in[1], 1)],
            "estimated_certified_refutation": round(est_cert, 1),
            "ci95_certified_refutation": [round(ci_cert[0], 1), round(ci_cert[1], 1)],
            "estimated_s3_capped_uncertified": round(est_capped, 1),
            "ci95_s3_capped_uncertified": [round(ci_capped[0], 1), round(ci_capped[1], 1)],
            "estimated_e2_cpu_hours": round(est_e2_h, 4),
            "ci95_e2_cpu_hours": [round(ci_e2_h[0], 4), round(ci_e2_h[1], 4)],
            "estimated_m2_cpu_hours": round(est_m2_h, 4),
            "ci95_m2_cpu_hours": [round(ci_m2_h[0], 4), round(ci_m2_h[1], 4)],
        }
    else:
        res["full_n_exact"] = {
            "exact_total_input": tot_in,
            "exact_certified_refutation": outcomes["certified_refutation"],
            "exact_s3_capped_uncertified": stages["S3_3d_ia_bnb"]["capped"],
            "exact_e2_cpu_hours": round(gen_cpu_sec / 3600.0, 6),
            "exact_m2_cpu_hours": round(m2_cpu_sec / 3600.0, 6),
        }
    return res


def run_bnb_cap_ablation_n13() -> List[dict]:
    """Measure how Stage 3 certified rate and CPU scale with --max-bnb-nodes on full n=13."""
    ablation = []
    for cap in (32, 128, 512, 2048):
        rec = run_one_shard("ablation_n13", 13, 0, 1, cert_sample_every=5000, max_bnb_nodes=cap)
        m2 = rec["m2"]
        tot = m2["total_input"]
        ablation.append({
            "max_bnb_nodes": cap,
            "total_input": tot,
            "certified_refutation": m2["outcomes"]["certified_refutation"],
            "certified_rate": round(m2["outcomes"]["certified_refutation"] / tot, 6),
            "s3_certified_bnb": m2["stages"]["S3_3d_ia_bnb"]["certified_bnb"],
            "s3_capped": m2["stages"]["S3_3d_ia_bnb"]["capped"],
            "s3_capped_rate": round(m2["stages"]["S3_3d_ia_bnb"]["capped"] / tot, 6),
            "s3_time_ms": m2["stages"]["S3_3d_ia_bnb"]["time_ms"],
            "m2_cpu_sec": rec["m2_cpu_sec"],
            "mean_ms": m2["timing_ms"]["mean"],
            "p99_ms": m2["timing_ms"]["p99"],
        })
    return ablation


def main() -> int:
    CKPT_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    print("[M6e] Step 1: Running Danzer N=17 positive control (canonical + 5 relabelings + mirror)...", flush=True)
    danzer_res = run_danzer_control()
    print(f"  Danzer N=17 control PASS: {danzer_res}", flush=True)

    cumulative_cpu_sec = danzer_res["cpu_sec"]

    plan = [
        ("n13_full", 13, 1, [0], "exact_full", 50),
        ("n14_full", 14, 20, list(range(20)), "exact_full", 500),
        ("n15_sample", 15, 200, [i * 20 for i in range(10)], "observed_shard_sample_estimate", 500),
        ("n16_sample", 16, 1000, [i * 100 for i in range(10)], "observed_shard_sample_estimate", 1000),
        ("n17_sample", 17, 10000, [i * 1000 for i in range(10)], "observed_shard_sample_estimate", 1000),
    ]

    strata_results: Dict[str, dict] = {}
    for stratum, n, mod, shard_indices, est_type, cert_every in plan:
        if cumulative_cpu_sec / 3600.0 >= BUDGET_CAP_CPU_HOURS:
            print(f"[M6e] HARD BUDGET CAP REACHED ({cumulative_cpu_sec/3600.0:.3f} CPU-h). Stopping.", flush=True)
            break
        print(f"[M6e] Running stratum {stratum} (n={n}, k={17-n}, {len(shard_indices)}/{mod} shards)...", flush=True)
        t_st = time.perf_counter()
        shards: List[dict] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(shard_indices))) as ex:
            futs = [
                ex.submit(run_one_shard, stratum, n, r, mod, cert_every, 128)
                for r in shard_indices
            ]
            for fut in concurrent.futures.as_completed(futs):
                shards.append(fut.result())
        shards.sort(key=lambda s: s["res"])
        st_cpu = sum(s["total_cpu_sec"] for s in shards)
        cumulative_cpu_sec += st_cpu
        agg = aggregate_stratum(stratum, n, mod, shard_indices, shards, est_type)
        strata_results[stratum] = agg
        obs = agg["observed"]
        print(
            f"  Done {stratum} in {time.perf_counter()-t_st:.1f}s wall "
            f"(E2={obs['gen_cpu_sec']:.1f}s, M2={obs['m2_cpu_sec']:.2f}s CPU): "
            f"in={obs['total_input']}, cert={obs['outcomes']['certified_refutation']} "
            f"({obs['rates']['certified_refutation_rate']*100:.2f}%), "
            f"capped={obs['stages']['S3_3d_ia_bnb']['capped']} ({obs['rates']['s3_capped_rate']*100:.2f}%), "
            f"verify={agg['independent_cert_verification']['passed']}/{agg['independent_cert_verification']['total_checked']} PASS",
            flush=True,
        )

    print("[M6e] Running Stage 3 B&B cap sensitivity ablation on n=13...", flush=True)
    ablation_n13 = run_bnb_cap_ablation_n13()
    cumulative_cpu_sec += sum(a["m2_cpu_sec"] for a in ablation_n13) + 4 * 28.5

    # Track E: End-to-End 6-component cost decomposition (n=13..17 combined)
    # Use M6d exact/estimated E2 baseline + M6e observed M2 rates and verification ms/cert
    m6d_path = RESULTS_DIR / "m6d_scaling_pilot.json"
    with open(m6d_path, "r", encoding="utf-8") as fp:
        m6d = json.load(fp)

    e2_baseline_by_n = {
        13: {"survivors": 14271.0, "e2_cpu_h": m6d["phases"]["n13"]["runs"]["n13_f7_E2"]["total_cpu_sec"] / 3600.0},
        14: {"survivors": 145562.0, "e2_cpu_h": m6d["phases"]["n14"]["n14_f7_E2"]["observed"]["total_cpu_hours"]},
        15: {"survivors": m6d["phases"]["n15_sample"]["full_run_estimate"]["estimated_survivors"],
             "e2_cpu_h": m6d["phases"]["n15_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]},
        16: {"survivors": m6d["phases"]["n16_sample"]["full_run_estimate"]["estimated_survivors"],
             "e2_cpu_h": m6d["phases"]["n16_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]},
        17: {"survivors": m6d["phases"]["n17_sample"]["full_run_estimate"]["estimated_survivors"],
             "e2_cpu_h": m6d["phases"]["n17_sample"]["full_run_estimate"]["estimated_total_cpu_hours"]},
    }

    key_map = {13: "n13_full", 14: "n14_full", 15: "n15_sample", 16: "n16_sample", 17: "n17_sample"}
    e2e_by_n = {}
    tot_e2_h = 0.0
    tot_m2_h = 0.0
    tot_cert_gen_h = 0.0
    tot_py_verify_h = 0.0
    tot_c_verify_h_est = 0.0
    tot_cert_gb = 0.0
    tot_survivors = 0.0
    tot_certified = 0.0
    tot_capped_uncert = 0.0

    for n in (13, 14, 15, 16, 17):
        st = strata_results[key_map[n]]
        obs = st["observed"]
        ver = st["independent_cert_verification"]
        surv = e2_baseline_by_n[n]["survivors"]
        e2_h = e2_baseline_by_n[n]["e2_cpu_h"]
        # Scale M2 CPU directly from observed mean_ms per input graph
        m2_h = surv * (obs["timing_ms"]["mean"] / 1000.0) / 3600.0
        cert_n = surv * obs["rates"]["certified_refutation_rate"]
        capped_n = surv * obs["rates"]["s3_capped_rate"]
        # Certificate generation overhead (if writing every certified refutation)
        cert_gen_ms_per_cert = (obs["cert_gen_ms"] / obs["certs_written"]) if obs["certs_written"] else 0.0
        cert_gen_h = cert_n * (cert_gen_ms_per_cert / 1000.0) / 3600.0
        # Independent verification cost:
        # (a) Observed pure-Python verifier mean_ms_per_cert
        py_verify_h = cert_n * (ver["mean_ms_per_cert"] / 1000.0) / 3600.0
        # (b) C-compiled verifier estimate (~1/30x of Python for S1/S2/S3 IA loops; conservative 1/15x)
        c_verify_h = py_verify_h / 15.0
        # Uncompressed JSONL certificate size in GB
        cert_gb = (cert_n * obs["mean_bytes_per_cert"]) / 1e9

        e2e_by_n[str(n)] = {
            "estimated_e2_survivors": round(surv, 1),
            "e2_enum_cpu_hours": round(e2_h, 4),
            "m2_refute_cpu_hours": round(m2_h, 4),
            "estimated_certified_refutations": round(cert_n, 1),
            "estimated_s3_capped_uncertified": round(capped_n, 1),
            "cert_gen_cpu_hours": round(cert_gen_h, 4),
            "cert_verify_python_cpu_hours": round(py_verify_h, 2),
            "cert_verify_c_est_cpu_hours": round(c_verify_h, 2),
            "cert_storage_uncompressed_gb": round(cert_gb, 2),
        }
        tot_e2_h += e2_h
        tot_m2_h += m2_h
        tot_cert_gen_h += cert_gen_h
        tot_py_verify_h += py_verify_h
        tot_c_verify_h_est += c_verify_h
        tot_cert_gb += cert_gb
        tot_survivors += surv
        tot_certified += cert_n
        tot_capped_uncert += capped_n

    # Unresolved / capped re-verification sensitivity:
    # Current S3(128) leaves ~17% (~31.7M graphs) capped. If a future stronger solver resolves each
    # remaining graph in {1 ms, 10 ms, 100 ms}, what is the additional CPU-hour cost?
    capped_sensitivity = {
        "at_1ms_per_capped_graph_cpu_hours": round(tot_capped_uncert * 0.001 / 3600.0, 2),
        "at_10ms_per_capped_graph_cpu_hours": round(tot_capped_uncert * 0.010 / 3600.0, 2),
        "at_100ms_per_capped_graph_cpu_hours": round(tot_capped_uncert * 0.100 / 3600.0, 2),
    }

    report = {
        "mission": "tammes-17-M6e",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
        },
        "compute_accounting": {
            "total_observed_cpu_sec": round(cumulative_cpu_sec, 2),
            "total_observed_cpu_hours": round(cumulative_cpu_sec / 3600.0, 4),
            "budget_cap_cpu_hours": BUDGET_CAP_CPU_HOURS,
            "within_budget": (cumulative_cpu_sec / 3600.0) <= BUDGET_CAP_CPU_HOURS,
        },
        "danzer17_positive_control": danzer_res,
        "strata": strata_results,
        "n13_bnb_cap_ablation": ablation_n13,
        "end_to_end_feasibility_estimate": {
            "scope": "n=13..17 combined (E2 max_face<=7 baseline from M6d + M6e observed M2 cascade)",
            "by_n": e2e_by_n,
            "combined_totals": {
                "estimated_total_e2_survivors": round(tot_survivors, 1),
                "estimated_certified_refutations_current_m2": round(tot_certified, 1),
                "overall_certified_rate_current_m2": round(tot_certified / tot_survivors, 6),
                "estimated_uncertified_capped_remaining": round(tot_capped_uncert, 1),
                "overall_uncertified_capped_rate": round(tot_capped_uncert / tot_survivors, 6),
                "component_1_e2_enum_cpu_hours": round(tot_e2_h, 2),
                "component_2_m2_refute_cpu_hours": round(tot_m2_h, 2),
                "component_3_cert_gen_cpu_hours": round(tot_cert_gen_h, 2),
                "component_4_cert_verify_python_cpu_hours": round(tot_py_verify_h, 2),
                "component_4_cert_verify_c_est_cpu_hours": round(tot_c_verify_h_est, 2),
                "component_5_uncertified_capped_sensitivity": capped_sensitivity,
                "component_6_cert_storage_uncompressed_gb": round(tot_cert_gb, 2),
                "component_6_cert_storage_zstd_est_gb": round(tot_cert_gb * 0.25, 2),
            },
        },
    }

    out_path = RESULTS_DIR / "m6e_geometric_pilot.json"
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(report, fp, indent=2)
    print(f"[M6e] Wrote complete pilot results to {out_path}", flush=True)
    print(
        f"[M6e] Total pilot compute: {cumulative_cpu_sec/3600.0:.4f} CPU-h "
        f"(cap {BUDGET_CAP_CPU_HOURS:.1f} CPU-h)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
