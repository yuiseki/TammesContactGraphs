#!/usr/bin/env python3
"""Paired M2-v1 vs M2-v2 Rigorous Geometric Refutation Pilot & Independent Holdout (Tammes N=17, M6f).

Architecture:
1. Executes 128-bit MPFR 5-gon lemma proof (`build/verify_m2_strict_mpfr --verify-5gon-lemmas`).
2. Executes Danzer N=17 positive control (7 isomorphic/mirror copies) under M2-v2 pf=0 and pf=63.
3. Audits legacy M2-v1 certificates (n=12 + M6e checkpoints) with `build/verify_m2_strict_mpfr`.
4. Generates and caches E2 survivor streams (`plantri_m6 -p -f7 | independent_class_filter_m6_fast`)
   once per shard so all M2 variants (M2-v1, M2-v2 pf=0, individual Track B ablations, M2-v2 pf=63)
   are benchmarked on 100% identical candidate sets.
5. Evaluates BOTH the M6e dev sample (`n=13, 14, 15, 16, 17` shards `0,1000..9000/10000`) AND
   an independent disjoint `n=17` holdout (`500,1500..9500/10000`) never used during development.
6. Cross-verifies ALL sampled M2-v2 certificates from every stratum and holdout using the
   independent 128-bit MPFR + exact GMP rational verifier (`build/verify_m2_strict_mpfr`).
7. Writes complete paired results, marginal Track B gains, and full-space E2+M2-v2 projections
   to `results/m6f_geometric_pilot.json`.
"""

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
CERT_DIR = BUILD_DIR / "m6f_certs"

PLANTRI_BIN = BUILD_DIR / "plantri_m6"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_V1_BIN = BUILD_DIR / "m2_geometric_refuter"
M2_V2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

BUDGET_CAP_CPU_HOURS = 10.0
WORKERS = 10
PLANAR_HEADER = b">>planar_code<<"

DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)

TRACK_B_VARIANTS = [
    ("pf0_v1_sound", 0),
    ("pf1_P1a_cap_ub", 1),
    ("pf2_P1b_reg_ub", 2),
    ("pf4_P2a_5gon_lb", 4),
    ("pf8_P2b_5gon_adj", 8),
    ("pf16_P3_r3_close", 16),
    ("pf32_P4_chain_adj", 32),
    ("pf63_M2v2_all", 63),
]


def rss_bytes_to_mb(raw_rss: int) -> float:
    if sys.platform == "darwin":
        return raw_rss / (1024.0 * 1024.0)
    return raw_rss / 1024.0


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


def run_5gon_lemma_proof() -> dict:
    proc = subprocess.run(
        [str(VERIFIER_BIN), "--verify-5gon-lemmas"],
        capture_output=True,
        check=True,
    )
    res = json.loads(proc.stdout.decode("utf-8"))
    if not res.get("proved"):
        raise RuntimeError(f"HARD STOP: 5-gon lemma MPFR proof failed: {res}")
    return res


def run_danzer_control() -> dict:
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

    out = {}
    for label, pf in (("pf0_v1_sound", 0), ("pf63_M2v2_all", 63)):
        proc = subprocess.run(
            [str(M2_V2_BIN), "--poly-flags", str(pf)],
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
            raise RuntimeError(f"HARD STOP: Danzer N=17 control failed on {label}: {res}")
        out[label] = {
            "copies_tested": 7,
            "certified_refutation": res["outcomes"]["certified_refutation"],
            "feasible_candidate": res["outcomes"]["feasible_candidate"],
            "conservation_ok": res["conservation_ok"],
            "cpu_sec": res["cpu_sec"],
        }
    return out


def audit_legacy_v1_certs() -> dict:
    results = {}
    targets = [("n12_v1_certs", BUILD_DIR / "n12_certs.jsonl")]
    m6e_dir = BUILD_DIR / "m6e_pilot_checkpoints"
    for name in ("n13_full", "n14_full", "n15_sample", "n16_sample", "n17_sample"):
        p = m6e_dir / f"{name}_combined_certs.jsonl"
        if p.exists():
            targets.append((f"m6e_{name}", p))
    tot_checked = tot_passed = tot_failed = 0
    for label, path in targets:
        if not path.exists():
            continue
        proc = subprocess.run([str(VERIFIER_BIN), str(path)], capture_output=True, check=True)
        res = json.loads(proc.stdout.decode("utf-8"))
        if res["failed"] != 0:
            raise RuntimeError(f"HARD STOP: Legacy M2-v1 cert audit failed on {label}: {res}")
        results[label] = res
        tot_checked += res["total_checked"]
        tot_passed += res["passed"]
        tot_failed += res["failed"]
    return {
        "total_checked": tot_checked,
        "total_passed": tot_passed,
        "total_failed": tot_failed,
        "by_source": results,
    }


def ensure_shard_cached(stratum: str, n: int, res_idx: int, mod: int) -> dict:
    pc_path = CACHE_DIR / f"{stratum}_r{res_idx}_m{mod}.pc"
    meta_path = CACHE_DIR / f"{stratum}_r{res_idx}_m{mod}.meta.json"
    if pc_path.exists() and meta_path.exists():
        with open(meta_path, "r", encoding="utf-8") as fp:
            return json.load(fp)

    plantri_cmd = [str(PLANTRI_BIN), "-p", "-f7", str(n)]
    if mod > 1:
        plantri_cmd.append(f"{res_idx}/{mod}")
    filter_cmd = [str(FILTER_BIN), "--mode", "production", "--emit-survivors", "-"]

    t0 = time.perf_counter()
    p1 = subprocess.Popen(plantri_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    with open(pc_path, "wb") as out_fp:
        p2 = subprocess.Popen(filter_cmd, stdin=p1.stdout, stdout=out_fp, stderr=subprocess.PIPE)
        p1.stdout.close()
        _, f_err = p2.communicate()
        _, p1_err = p1.communicate()
    wall_sec = time.perf_counter() - t0
    if p1.returncode != 0 or p2.returncode != 0:
        raise RuntimeError(f"E2 cache failed on {stratum} {res_idx}/{mod}: rc=({p1.returncode},{p2.returncode})")
    gen_cpu_sec = parse_plantri_cpu(p1_err.decode("utf-8", errors="replace"))
    meta = {
        "stratum": stratum,
        "n": n,
        "res": res_idx,
        "mod": mod,
        "pc_file": pc_path.name,
        "pc_bytes": pc_path.stat().st_size,
        "gen_cpu_sec": round(gen_cpu_sec, 4),
        "wall_sec": round(wall_sec, 4),
    }
    with open(meta_path, "w", encoding="utf-8") as fp:
        json.dump(meta, fp)
    return meta


def run_m2_on_shard(
    variant_name: str,
    is_v2: bool,
    poly_flags: int,
    pc_path: Path,
    cert_path: Path,
    cert_sample_every: int,
    max_bnb_nodes: int = 128,
) -> dict:
    if is_v2:
        cmd = [
            str(M2_V2_BIN),
            "--poly-flags", str(poly_flags),
            "--max-bnb-nodes", str(max_bnb_nodes),
        ]
    else:
        cmd = [
            str(M2_V1_BIN),
            "--max-bnb-nodes", str(max_bnb_nodes),
        ]
    if cert_sample_every > 0:
        cmd.extend(["--certs-out", str(cert_path), "--cert-sample-every", str(cert_sample_every)])

    with open(pc_path, "rb") as in_fp:
        proc = subprocess.run(cmd, stdin=in_fp, capture_output=True, check=True)
    m2_json = json.loads(proc.stdout.decode("utf-8"))
    if not m2_json["conservation_ok"] or m2_json["outcomes"]["error"] != 0:
        raise RuntimeError(f"HARD STOP: Conservation/error failure on {variant_name} {pc_path.name}: {m2_json}")
    return m2_json


def aggregate_variant_results(
    stratum: str,
    variant_name: str,
    n: int,
    mod: int,
    shard_metas: List[dict],
    shard_m2s: List[dict],
    cert_paths: List[Path],
    verify_strict: bool,
) -> dict:
    tot_in = sum(m["total_input"] for m in shard_m2s)
    tot_acc = sum(m["total_accounted"] for m in shard_m2s)
    cons_ok = all(m["conservation_ok"] for m in shard_m2s) and (tot_in == tot_acc)

    outcomes = {
        k: sum(m["outcomes"][k] for m in shard_m2s)
        for k in ("certified_refutation", "uncertified_numerical_rejection", "unresolved", "feasible_candidate", "error")
    }
    s3_stage_key = "S3_3d_ia_tree" if "S3_3d_ia_tree" in shard_m2s[0]["stages"] else "S3_3d_ia_bnb"
    s3_key_bnb = "certified_tree" if "certified_tree" in shard_m2s[0]["stages"][s3_stage_key] else "certified_bnb"
    stages = {
        "S1_angle_lp": {
            "applied": sum(m["stages"]["S1_angle_lp"]["applied"] for m in shard_m2s),
            "certified": sum(m["stages"]["S1_angle_lp"]["certified"] for m in shard_m2s),
            "time_ms": round(sum(m["stages"]["S1_angle_lp"]["time_ms"] for m in shard_m2s), 3),
        },
        "S2_interval_prop": {
            "applied": sum(m["stages"]["S2_interval_prop"]["applied"] for m in shard_m2s),
            "certified": sum(m["stages"]["S2_interval_prop"]["certified"] for m in shard_m2s),
            "time_ms": round(sum(m["stages"]["S2_interval_prop"]["time_ms"] for m in shard_m2s), 3),
        },
        "S3_3d_ia_bnb": {
            "applied": sum(m["stages"][s3_stage_key]["applied"] for m in shard_m2s),
            "certified_rigid": sum(m["stages"][s3_stage_key]["certified_rigid"] for m in shard_m2s),
            "certified_tree": sum(m["stages"][s3_stage_key][s3_key_bnb] for m in shard_m2s),
            "capped": sum(m["stages"][s3_stage_key]["capped"] for m in shard_m2s),
            "total_bnb_nodes": sum(m["stages"][s3_stage_key]["total_bnb_nodes"] for m in shard_m2s),
            "time_ms": round(sum(m["stages"][s3_stage_key]["time_ms"] for m in shard_m2s), 3),
        },
        "S4_numopt_screen": {
            "applied": sum(m["stages"]["S4_numopt_screen"]["applied"] for m in shard_m2s),
            "feasible": sum(m["stages"]["S4_numopt_screen"]["feasible"] for m in shard_m2s),
            "uncertified_rejected": sum(m["stages"]["S4_numopt_screen"]["uncertified_rejected"] for m in shard_m2s),
            "unresolved": sum(m["stages"]["S4_numopt_screen"]["unresolved"] for m in shard_m2s),
            "time_ms": round(sum(m["stages"]["S4_numopt_screen"]["time_ms"] for m in shard_m2s), 3),
        },
    }

    def merge_strat(key: str, subkeys: Tuple[str, str]) -> dict:
        out = {}
        for sk in subkeys:
            bnb_f = "s3_tree" if "s3_tree" in shard_m2s[0][key][sk] else "s3_bnb"
            d = {
                "total": sum(m[key][sk]["total"] for m in shard_m2s),
                "certified": sum(m[key][sk]["certified"] for m in shard_m2s),
                "s1": sum(m[key][sk]["s1"] for m in shard_m2s),
                "s2": sum(m[key][sk]["s2"] for m in shard_m2s),
                "s3_rigid": sum(m[key][sk]["s3_rigid"] for m in shard_m2s),
                "s3_tree": sum(m[key][sk][bnb_f] for m in shard_m2s),
                "s3_capped": sum(m[key][sk]["s3_capped"] for m in shard_m2s),
                "uncert_num": sum(m[key][sk]["uncert_num"] for m in shard_m2s),
                "unresolved": sum(m[key][sk]["unresolved"] for m in shard_m2s),
                "feasible": sum(m[key][sk]["feasible"] for m in shard_m2s),
                "total_ms": round(sum(m[key][sk]["total_ms"] for m in shard_m2s), 3),
            }
            d["certified_rate"] = round(d["certified"] / d["total"], 6) if d["total"] else 0.0
            d["mean_ms"] = round(d["total_ms"] / d["total"], 6) if d["total"] else 0.0
            out[sk] = d
        return out

    strat_maxf = merge_strat("stratified_by_max_face", ("max_face_le_6", "max_face_eq_7"))
    strat_f567 = merge_strat("stratified_by_large_faces", ("triquad_only", "has_567_gon"))

    def wavg_q(qname: str) -> float:
        return sum(m["timing_ms"][qname] * m["total_input"] for m in shard_m2s) / tot_in if tot_in else 0.0

    timing_ms = {
        "mean": round(wavg_q("mean"), 6),
        "median": round(wavg_q("median"), 6),
        "p90": round(wavg_q("p90"), 6),
        "p95": round(wavg_q("p95"), 6),
        "p99": round(wavg_q("p99"), 6),
        "max": round(max(m["timing_ms"]["max"] for m in shard_m2s), 6),
    }

    m2_cpu_sec = sum(float(m["cpu_sec"]) for m in shard_m2s)
    gen_cpu_sec = sum(float(sm["gen_cpu_sec"]) for sm in shard_metas)
    cert_gen_ms = sum(float(m["cert_gen_ms"]) for m in shard_m2s)
    certs_written = sum(int(m["certs_written"]) for m in shard_m2s)
    peak_rss_mb = max(rss_bytes_to_mb(m["peak_rss_raw"]) for m in shard_m2s)

    rates = {
        "certified_refutation_rate": round(outcomes["certified_refutation"] / tot_in, 6) if tot_in else 0.0,
        "s1_rate": round(stages["S1_angle_lp"]["certified"] / tot_in, 6) if tot_in else 0.0,
        "s2_rate": round(stages["S2_interval_prop"]["certified"] / tot_in, 6) if tot_in else 0.0,
        "s3_rigid_rate": round(stages["S3_3d_ia_bnb"]["certified_rigid"] / tot_in, 6) if tot_in else 0.0,
        "s3_tree_rate": round(stages["S3_3d_ia_bnb"]["certified_tree"] / tot_in, 6) if tot_in else 0.0,
        "s3_capped_rate": round(stages["S3_3d_ia_bnb"]["capped"] / tot_in, 6) if tot_in else 0.0,
        "uncertified_numerical_rejection_rate": round(outcomes["uncertified_numerical_rejection"] / tot_in, 6) if tot_in else 0.0,
        "unresolved_rate": round(outcomes["unresolved"] / tot_in, 6) if tot_in else 0.0,
        "feasible_candidate_rate": round(outcomes["feasible_candidate"] / tot_in, 6) if tot_in else 0.0,
    }

    strict_verify = None
    cert_bytes = 0
    if verify_strict and cert_paths:
        combined = CERT_DIR / f"{stratum}_{variant_name}_combined.jsonl"
        with open(combined, "wb") as out_fp:
            for cp in cert_paths:
                if cp.exists():
                    out_fp.write(cp.read_bytes())
        cert_bytes = combined.stat().st_size
        proc = subprocess.run([str(VERIFIER_BIN), str(combined)], capture_output=True, check=True)
        strict_verify = json.loads(proc.stdout.decode("utf-8"))
        if strict_verify["failed"] != 0:
            raise RuntimeError(
                f"HARD STOP: Strict MPFR/GMP verification FAILED on {stratum}/{variant_name}: {strict_verify}"
            )

    out = {
        "variant": variant_name,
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
        "refutations_per_cpu_sec": round(outcomes["certified_refutation"] / m2_cpu_sec, 2) if m2_cpu_sec > 0 else 0.0,
        "certs_written": certs_written,
        "cert_bytes_total": cert_bytes,
        "mean_bytes_per_cert": round(cert_bytes / certs_written, 2) if certs_written and cert_bytes else 0.0,
        "cert_gen_ms": round(cert_gen_ms, 3),
        "peak_rss_mb": round(peak_rss_mb, 3),
    }
    if strict_verify is not None:
        out["strict_mpfr_verification"] = strict_verify

    if len(shard_m2s) < mod:
        est_in, ci_in = mean_ci95([float(m["total_input"]) for m in shard_m2s], scale=float(mod))
        est_cert, ci_cert = mean_ci95([float(m["outcomes"]["certified_refutation"]) for m in shard_m2s], scale=float(mod))
        est_cap, ci_cap = mean_ci95([float(m["stages"][s3_stage_key]["capped"]) for m in shard_m2s], scale=float(mod))
        est_m2_h, ci_m2_h = mean_ci95([float(m["cpu_sec"]) / 3600.0 for m in shard_m2s], scale=float(mod))
        out["full_n_estimate"] = {
            "estimated_total_input": round(est_in, 1),
            "ci95_total_input": [round(ci_in[0], 1), round(ci_in[1], 1)],
            "estimated_certified_refutation": round(est_cert, 1),
            "ci95_certified_refutation": [round(ci_cert[0], 1), round(ci_cert[1], 1)],
            "estimated_s3_capped_uncertified": round(est_cap, 1),
            "ci95_s3_capped_uncertified": [round(ci_cap[0], 1), round(ci_cap[1], 1)],
            "estimated_m2_cpu_hours": round(est_m2_h, 4),
            "ci95_m2_cpu_hours": [round(ci_m2_h[0], 4), round(ci_m2_h[1], 4)],
        }
    return out


def main() -> int:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    t_all = time.perf_counter()
    cumulative_cpu_sec = 0.0

    print("[M6f] Step 1: Running 128-bit MPFR 5-gon lemma proof (P2a & P2b)...", flush=True)
    fivegon_proof = run_5gon_lemma_proof()
    cumulative_cpu_sec += fivegon_proof["elapsed_ms"] / 1000.0
    print(f"  5-gon MPFR proof PASS: {fivegon_proof['boxes_total']} boxes in {fivegon_proof['elapsed_ms']:.1f} ms", flush=True)

    print("[M6f] Step 2: Running Danzer N=17 positive control (7 copies) under M2-v2...", flush=True)
    danzer_res = run_danzer_control()
    cumulative_cpu_sec += sum(v["cpu_sec"] for v in danzer_res.values())
    print(f"  Danzer N=17 control PASS: {danzer_res}", flush=True)

    print("[M6f] Step 3: Auditing legacy M2-v1 certificates with 128-bit MPFR + exact GMP...", flush=True)
    v1_audit = audit_legacy_v1_certs()
    print(
        f"  Legacy M2-v1 strict audit PASS: {v1_audit['total_passed']}/{v1_audit['total_checked']} "
        f"(0 failures)",
        flush=True,
    )

    plan = [
        # (stratum, n, mod, shard_indices, estimate_type, cert_every, run_full_ablation)
        ("n13_full", 13, 1, [0], "exact_full", 50, True),
        ("n14_full", 14, 20, list(range(20)), "exact_full", 500, False),
        ("n15_sample", 15, 200, [i * 20 for i in range(10)], "dev_shard_sample", 500, False),
        ("n16_sample", 16, 1000, [i * 100 for i in range(10)], "dev_shard_sample", 1000, False),
        ("n17_dev_sample", 17, 10000, [i * 1000 for i in range(10)], "dev_shard_sample", 500, True),
        ("n17_holdout_sample", 17, 10000, [500 + i * 1000 for i in range(10)], "independent_holdout_sample", 500, False),
    ]

    strata_out: Dict[str, dict] = {}
    for stratum, n, mod, shard_indices, est_type, cert_every, do_ablation in plan:
        if cumulative_cpu_sec / 3600.0 >= BUDGET_CAP_CPU_HOURS:
            print(f"[M6f] HARD BUDGET CAP REACHED ({cumulative_cpu_sec/3600.0:.3f} CPU-h). Stopping.", flush=True)
            break

        print(f"[M6f] Stratum {stratum} (n={n}, {len(shard_indices)}/{mod} shards, {est_type}): caching E2 survivors...", flush=True)
        t_st = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(shard_indices))) as ex:
            metas = list(ex.map(lambda r: ensure_shard_cached(stratum, n, r, mod), shard_indices))
        metas.sort(key=lambda m: m["res"])
        gen_cpu = sum(m["gen_cpu_sec"] for m in metas)
        cumulative_cpu_sec += gen_cpu
        print(f"  E2 cache ready in {time.perf_counter()-t_st:.1f}s wall (E2 CPU={gen_cpu:.1f}s)", flush=True)

        variants_to_run = [("M2v1_baseline", False, 0)]
        if do_ablation:
            for vname, pf in TRACK_B_VARIANTS:
                variants_to_run.append((vname, True, pf))
        else:
            variants_to_run.append(("pf0_v1_sound", True, 0))
            variants_to_run.append(("pf63_M2v2_all", True, 63))

        var_results: Dict[str, dict] = {}
        for vname, is_v2, pf in variants_to_run:
            # Strictly verify certificates for M2-v2 pf=63 on EVERY stratum (and pf=0 on n13/n17_dev)
            do_certs = (vname == "pf63_M2v2_all") or (vname == "pf0_v1_sound" and stratum in ("n13_full", "n17_dev_sample"))
            c_every = cert_every if do_certs else 0
            cert_paths = [CERT_DIR / f"{stratum}_{vname}_r{m['res']}.jsonl" for m in metas]

            def _run_one(idx: int) -> dict:
                pc_p = CACHE_DIR / metas[idx]["pc_file"]
                return run_m2_on_shard(vname, is_v2, pf, pc_p, cert_paths[idx], c_every, 128)

            with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(metas))) as ex:
                m2_list = list(ex.map(_run_one, range(len(metas))))
            agg = aggregate_variant_results(stratum, vname, n, mod, metas, m2_list, cert_paths if do_certs else [], do_certs)
            cumulative_cpu_sec += agg["m2_cpu_sec"]
            var_results[vname] = agg

        v1 = var_results["M2v1_baseline"]
        v0 = var_results["pf0_v1_sound"]
        v2 = var_results["pf63_M2v2_all"]
        ver = v2["strict_mpfr_verification"]
        print(
            f"  {stratum} (in={v2['total_input']}): "
            f"v1={v1['rates']['certified_refutation_rate']*100:.2f}% | "
            f"v2_pf0={v0['rates']['certified_refutation_rate']*100:.2f}% | "
            f"v2_pf63={v2['rates']['certified_refutation_rate']*100:.2f}% "
            f"(capped: {v1['stages']['S3_3d_ia_bnb']['capped']} -> {v2['stages']['S3_3d_ia_bnb']['capped']}, "
            f"M2 CPU={v2['m2_cpu_sec']:.2f}s, MPFR verify={ver['passed']}/{ver['total_checked']} PASS @ {ver['mean_ms_per_cert']:.3f} ms/cert)",
            flush=True,
        )

        # Compute marginal Track B ablation table if full ablation was run
        marginal_table = []
        if do_ablation:
            base_cert = v0["outcomes"]["certified_refutation"]
            base_rate = v0["rates"]["certified_refutation_rate"]
            for vname, pf in TRACK_B_VARIANTS:
                vr = var_results[vname]
                marginal_table.append({
                    "variant": vname,
                    "poly_flags": pf,
                    "certified_refutation": vr["outcomes"]["certified_refutation"],
                    "certified_rate": vr["rates"]["certified_refutation_rate"],
                    "delta_certified_vs_pf0": vr["outcomes"]["certified_refutation"] - base_cert,
                    "delta_rate_pp_vs_pf0": round((vr["rates"]["certified_refutation_rate"] - base_rate) * 100.0, 4),
                    "s3_capped": vr["stages"]["S3_3d_ia_bnb"]["capped"],
                    "m2_cpu_sec": vr["m2_cpu_sec"],
                    "refutations_per_cpu_sec": vr["refutations_per_cpu_sec"],
                })

        strata_out[stratum] = {
            "stratum": stratum,
            "n": n,
            "k": 17 - n,
            "estimate_type": est_type,
            "sharding": {
                "mod": mod,
                "sampled_shards": len(shard_indices),
                "shard_indices": shard_indices,
                "sample_fraction": round(len(shard_indices) / mod, 6),
            },
            "gen_cpu_sec": round(gen_cpu, 4),
            "variants": var_results,
            "marginal_ablation_vs_pf0": marginal_table,
        }

    # Full-space End-to-End Projections (using M6d exact/estimated E2 baseline + M6f M2-v2 pf=63)
    with open(RESULTS_DIR / "m6d_scaling_pilot.json", "r", encoding="utf-8") as fp:
        m6d = json.load(fp)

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

    def build_projection(n17_key: str) -> dict:
        key_map = {13: "n13_full", 14: "n14_full", 15: "n15_sample", 16: "n16_sample", 17: n17_key}
        by_n = {}
        tot_surv = tot_e2 = tot_m2 = tot_cert = tot_cap = tot_mpfr_h = tot_gb = 0.0
        for n in (13, 14, 15, 16, 17):
            v2 = strata_out[key_map[n]]["variants"]["pf63_M2v2_all"]
            ver = v2["strict_mpfr_verification"]
            surv, e2_h = e2_base[n]
            m2_h = surv * (v2["timing_ms"]["mean"] / 1000.0) / 3600.0
            cert_n = surv * v2["rates"]["certified_refutation_rate"]
            cap_n = surv * v2["rates"]["s3_capped_rate"]
            mpfr_h = cert_n * (ver["mean_ms_per_cert"] / 1000.0) / 3600.0
            cert_gb = (cert_n * v2["mean_bytes_per_cert"]) / 1e9
            by_n[str(n)] = {
                "estimated_e2_survivors": round(surv, 1),
                "e2_enum_cpu_hours": round(e2_h, 4),
                "m2_v2_cpu_hours": round(m2_h, 4),
                "certified_rate": v2["rates"]["certified_refutation_rate"],
                "estimated_certified_refutations": round(cert_n, 1),
                "estimated_uncertified_remaining": round(cap_n, 1),
                "strict_mpfr_verify_cpu_hours": round(mpfr_h, 2),
                "cert_storage_uncompressed_gb": round(cert_gb, 2),
            }
            tot_surv += surv
            tot_e2 += e2_h
            tot_m2 += m2_h
            tot_cert += cert_n
            tot_cap += cap_n
            tot_mpfr_h += mpfr_h
            tot_gb += cert_gb
        return {
            "n17_source_stratum": n17_key,
            "by_n": by_n,
            "totals": {
                "estimated_total_e2_survivors": round(tot_surv, 1),
                "estimated_certified_refutations": round(tot_cert, 1),
                "overall_certified_rate": round(tot_cert / tot_surv, 6),
                "estimated_uncertified_remaining": round(tot_cap, 1),
                "overall_uncertified_rate": round(tot_cap / tot_surv, 6),
                "e2_enum_cpu_hours": round(tot_e2, 2),
                "m2_v2_cpu_hours": round(tot_m2, 2),
                "strict_mpfr_verify_cpu_hours": round(tot_mpfr_h, 2),
                "cert_storage_uncompressed_gb": round(tot_gb, 2),
                "cert_storage_zstd_est_gb": round(tot_gb * 0.25, 2),
            },
        }

    report = {
        "mission": "tammes-17-M6f",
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
            "wall_sec": round(time.perf_counter() - t_all, 2),
            "budget_cap_cpu_hours": BUDGET_CAP_CPU_HOURS,
            "within_budget": (cumulative_cpu_sec / 3600.0) <= BUDGET_CAP_CPU_HOURS,
        },
        "track_a_5gon_mpfr_proof": fivegon_proof,
        "track_a_danzer17_positive_control": danzer_res,
        "track_a_legacy_m2v1_strict_audit": v1_audit,
        "strata": strata_out,
        "full_space_projections_m2v2": {
            "using_n17_dev_sample": build_projection("n17_dev_sample"),
            "using_n17_independent_holdout": build_projection("n17_holdout_sample"),
        },
    }

    out_path = RESULTS_DIR / "m6f_geometric_pilot.json"
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(report, fp, indent=2)
    print(f"[M6f] Wrote complete results to {out_path}", flush=True)
    print(
        f"[M6f] Total pilot compute: {cumulative_cpu_sec/3600.0:.4f} CPU-h "
        f"(cap {BUDGET_CAP_CPU_HOURS:.1f} CPU-h), wall={time.perf_counter()-t_all:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
