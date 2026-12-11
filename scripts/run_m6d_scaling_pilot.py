#!/usr/bin/env python3
"""M6d Scaling Pilot & Pipeline Benchmark Runner (Track E).

Compares E0 (M6c reference), E1 (fast independent C filter), E2 (plantri_m6
output-time filter + fast verifier), E2_P1 (E2 + built-in `-e:MAXE`), and E3
(plantri_m6_pruned + `-e:MAXE` + fast verifier) with strict CPU-budget caps,
resumable JSONL shard checkpoints, exact shard-completeness validation, and
canonical graph-by-graph parity verification on n = 13.

Usage:
    python3 scripts/run_m6d_scaling_pilot.py --phase all --workers 10 --max-cpu-hours 8.0
    python3 scripts/run_m6d_scaling_pilot.py --phase n13 --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase n14 --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase n15-sample --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase n15-full --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase n16-sample --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase n17-sample --workers 10
    python3 scripts/run_m6d_scaling_pilot.py --phase assemble
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
CKPT_DIR = BUILD / "m6d_pilot_checkpoints"
RESULTS_PATH = ROOT / "results" / "m6d_scaling_pilot.json"

sys.path.insert(0, str(ROOT / "scripts"))
import compare_m6_survivors as cmp_mod  # noqa: E402

PLANTRI_MD5 = BUILD / "plantri_md5"
PLANTRI_M6 = BUILD / "plantri_m6"
PLANTRI_M6_PRUNED = BUILD / "plantri_m6_pruned"
FILTER_REF = BUILD / "independent_class_filter_m6"
FILTER_FAST = BUILD / "independent_class_filter_m6_fast"


def _rss_to_mb(ru_maxrss: int) -> float:
    if sys.platform == "darwin":
        return ru_maxrss / (1024.0 * 1024.0)
    return ru_maxrss / 1024.0


def _build_pipeline_cmds(
    pipeline: str,
    n: int,
    max_face: int,
    shard: Optional[Tuple[int, int]] = None,
    emit_path: Optional[Path] = None,
) -> Tuple[List[str], List[str]]:
    maxe = (5 * n) // 2
    shard_args = [f"{shard[0]}/{shard[1]}"] if shard is not None else []

    if pipeline == "E0":
        gcmd = [str(PLANTRI_MD5), "-p", f"-f{max_face}", str(n)] + shard_args
        fcmd = [str(FILTER_REF), "--max-face", str(max_face)]
    elif pipeline == "E1":
        gcmd = [str(PLANTRI_MD5), "-p", f"-f{max_face}", str(n)] + shard_args
        fcmd = [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"]
    elif pipeline == "E2":
        gcmd = [str(PLANTRI_M6), "-p", f"-f{max_face}", str(n)] + shard_args
        fcmd = [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"]
    elif pipeline == "E2_P1":
        gcmd = [str(PLANTRI_M6), "-p", f"-f{max_face}", f"-e:{maxe}", str(n)] + shard_args
        fcmd = [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"]
    elif pipeline == "E3":
        gcmd = [str(PLANTRI_M6_PRUNED), "-p", f"-f{max_face}", f"-e:{maxe}", str(n)] + shard_args
        fcmd = [str(FILTER_FAST), "--max-face", str(max_face), "--mode", "production"]
    else:
        raise ValueError(f"unknown pipeline: {pipeline}")

    if emit_path is not None:
        if pipeline == "E0":
            raise ValueError("E0 does not support --emit-survivors")
        fcmd = fcmd + ["--emit-survivors", str(emit_path)]

    return gcmd, fcmd


def run_single_pipe(
    pipeline: str,
    n: int,
    max_face: int,
    shard: Optional[Tuple[int, int]] = None,
    emit_path: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run one generator | verifier pipeline and measure exact CPU, wall, RSS, and counts."""
    gcmd, fcmd = _build_pipeline_cmds(pipeline, n, max_face, shard=shard, emit_path=emit_path)

    t0 = time.monotonic()
    p1 = subprocess.Popen(gcmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p2 = subprocess.Popen(fcmd, stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p1.stdout is not None and p2.stdout is not None and p2.stderr is not None and p1.stderr is not None
    p1.stdout.close()

    out2 = p2.stdout.read()
    err2 = p2.stderr.read()
    p2.stdout.close()
    p2.stderr.close()

    _, status2, rusage2 = os.wait4(p2.pid, 0)
    rc2 = os.waitstatus_to_exitcode(status2)

    err1 = p1.stderr.read()
    p1.stderr.close()
    _, status1, rusage1 = os.wait4(p1.pid, 0)
    rc1 = os.waitstatus_to_exitcode(status1)
    wall = time.monotonic() - t0

    if rc1 != 0 or rc2 != 0:
        raise RuntimeError(
            f"pipeline {pipeline} n={n} f={max_face} shard={shard} failed: "
            f"rc1={rc1} rc2={rc2} err1={err1.decode(errors='replace')} err2={err2.decode(errors='replace')}"
        )

    txt = out2.decode("utf-8")
    total_in = int(re.search(r"total_input=(\d+)", txt).group(1))
    pass_all = int(re.search(r"pass_all=(\d+)", txt).group(1))
    c1a_anom = int(re.search(r"c1a_anom=(\d+)", txt).group(1))
    inc_anom = int(re.search(r"inc_sum_anomalies=(\d+)", txt).group(1))
    a1_m = re.search(r"a1_impl_anom=(\d+)", txt)
    a1_anom = int(a1_m.group(1)) if a1_m else 0

    if c1a_anom != 0 or inc_anom != 0 or a1_anom != 0:
        raise RuntimeError(f"ANOMALY DETECTED in {pipeline} n={n} f={max_face} shard={shard}: {txt}")

    gen_cpu = rusage1.ru_utime + rusage1.ru_stime
    flt_cpu = rusage2.ru_utime + rusage2.ru_stime
    peak_rss_mb = max(_rss_to_mb(rusage1.ru_maxrss), _rss_to_mb(rusage2.ru_maxrss))

    return {
        "pipeline": pipeline,
        "n": n,
        "max_face": max_face,
        "res": shard[0] if shard else 0,
        "mod": shard[1] if shard else 1,
        "input_to_filter": total_in,
        "pass_all": pass_all,
        "c1a_anom": c1a_anom,
        "inc_sum_anomalies": inc_anom,
        "a1_impl_anom": a1_anom,
        "gen_cpu_sec": round(gen_cpu, 6),
        "filter_cpu_sec": round(flt_cpu, 6),
        "total_cpu_sec": round(gen_cpu + flt_cpu, 6),
        "wall_sec": round(wall, 6),
        "peak_rss_mb": round(peak_rss_mb, 3),
    }


def _load_ckpt(path: Path) -> Dict[int, Dict[str, Any]]:
    done: Dict[int, Dict[str, Any]] = {}
    if not path.exists():
        return done
    with path.open("r", encoding="utf-8") as fp:
        for line in fp:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            done[int(rec["res"])] = rec
    return done


def _append_ckpt(path: Path, rec: Dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fp:
        fp.write(json.dumps(rec) + "\n")
        fp.flush()


def _percentile(sorted_vals: List[float], p: float) -> float:
    if not sorted_vals:
        return 0.0
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    k = (len(sorted_vals) - 1) * p
    f = math.floor(k)
    c = math.ceil(k)
    if f == c:
        return sorted_vals[int(k)]
    return sorted_vals[f] * (c - k) + sorted_vals[c] * (k - f)


def _t_crit_95(df: int) -> float:
    """Two-sided 95% Student-t critical value for small-to-moderate df."""
    table = {
        1: 12.706, 2: 4.303, 3: 3.182, 4: 2.776, 5: 2.571,
        6: 2.447, 7: 2.365, 8: 2.306, 9: 2.262, 10: 2.228,
        11: 2.201, 12: 2.179, 13: 2.160, 14: 2.145, 15: 2.131,
        16: 2.120, 17: 2.110, 18: 2.101, 19: 2.093, 20: 2.086,
        24: 2.064, 29: 2.045, 39: 2.023, 49: 2.010,
    }
    if df <= 0:
        return 0.0
    if df in table:
        return table[df]
    if df < 24:
        return 2.086
    if df < 40:
        return 2.042
    if df < 100:
        return 2.000
    return 1.960


def summarize_shards(
    records: List[Dict[str, Any]],
    mod: int,
    is_full: bool,
    wall_sec: float,
    workers: int,
    completion_status: str,
) -> Dict[str, Any]:
    """Aggregate shard records into exact totals or statistical estimates with skew."""
    assert len(records) > 0
    recs = sorted(records, key=lambda r: r["res"])
    seen_res = [r["res"] for r in recs]
    if len(set(seen_res)) != len(seen_res):
        raise RuntimeError("duplicate shard detected during aggregation")
    if is_full and seen_res != list(range(mod)):
        raise RuntimeError(f"missing shards in full run: got {len(seen_res)}/{mod}")

    n = recs[0]["n"]
    max_face = recs[0]["max_face"]
    pipeline = recs[0]["pipeline"]

    tot_in = sum(r["input_to_filter"] for r in recs)
    tot_pass = sum(r["pass_all"] for r in recs)
    tot_gcpu = sum(r["gen_cpu_sec"] for r in recs)
    tot_fcpu = sum(r["filter_cpu_sec"] for r in recs)
    tot_cpu = sum(r["total_cpu_sec"] for r in recs)
    peak_rss = max(r["peak_rss_mb"] for r in recs)

    cpus = sorted(r["total_cpu_sec"] for r in recs)
    survs = sorted(float(r["pass_all"]) for r in recs)
    mean_cpu = statistics.mean(cpus)
    med_cpu = _percentile(cpus, 0.5)
    std_cpu = statistics.stdev(cpus) if len(cpus) > 1 else 0.0
    cv_cpu = (std_cpu / mean_cpu) if mean_cpu > 0 else 0.0

    mean_surv = statistics.mean(survs)
    std_surv = statistics.stdev(survs) if len(survs) > 1 else 0.0

    summary: Dict[str, Any] = {
        "pipeline": pipeline,
        "n": n,
        "k": 17 - n,
        "max_face": max_face,
        "estimate_type": "exact_full" if is_full else "observed_shard_sample_estimate",
        "completion_status": completion_status,
        "sharding": {
            "mod": mod,
            "sampled_shards": len(recs),
            "shard_indices": seen_res if len(seen_res) <= 50 else f"0..{mod - 1}",
            "workers": workers,
        },
        "observed": {
            "input_to_filter": tot_in,
            "pass_all": tot_pass,
            "c1a_anom": sum(r["c1a_anom"] for r in recs),
            "inc_sum_anomalies": sum(r["inc_sum_anomalies"] for r in recs),
            "a1_impl_anom": sum(r["a1_impl_anom"] for r in recs),
            "gen_cpu_sec": round(tot_gcpu, 4),
            "filter_cpu_sec": round(tot_fcpu, 4),
            "total_cpu_sec": round(tot_cpu, 4),
            "total_cpu_hours": round(tot_cpu / 3600.0, 6),
            "wall_sec": round(wall_sec, 4),
            "peak_rss_mb": round(peak_rss, 3),
        },
        "shard_skew_cpu_sec": {
            "min": round(cpus[0], 4),
            "p10": round(_percentile(cpus, 0.10), 4),
            "p50_median": round(med_cpu, 4),
            "mean": round(mean_cpu, 4),
            "p90": round(_percentile(cpus, 0.90), 4),
            "max": round(cpus[-1], 4),
            "std": round(std_cpu, 4),
            "cv": round(cv_cpu, 4),
            "max_over_median": round(cpus[-1] / med_cpu, 3) if med_cpu > 0 else None,
        },
    }

    if not is_full:
        k_s = len(recs)
        fpc = math.sqrt(max(0.0, (mod - k_s) / max(1, mod - 1)))
        tcrit = _t_crit_95(k_s - 1)
        se_cpu_total = mod * (std_cpu / math.sqrt(k_s)) * fpc if k_s > 1 else 0.0
        est_cpu_sec = mod * mean_cpu
        ci_cpu_lo = max(0.0, est_cpu_sec - tcrit * se_cpu_total)
        ci_cpu_hi = est_cpu_sec + tcrit * se_cpu_total

        se_surv_total = mod * (std_surv / math.sqrt(k_s)) * fpc if k_s > 1 else 0.0
        est_surv = mod * mean_surv
        ci_surv_lo = max(0.0, est_surv - tcrit * se_surv_total)
        ci_surv_hi = est_surv + tcrit * se_surv_total

        summary["full_run_estimate"] = {
            "estimated_total_cpu_sec": round(est_cpu_sec, 2),
            "estimated_total_cpu_hours": round(est_cpu_sec / 3600.0, 3),
            "ci95_cpu_hours": [round(ci_cpu_lo / 3600.0, 3), round(ci_cpu_hi / 3600.0, 3)],
            "estimated_survivors": round(est_surv, 1),
            "ci95_survivors": [round(ci_surv_lo, 1), round(ci_surv_hi, 1)],
            "sample_fraction": round(k_s / mod, 6),
        }

    return summary


def run_sharded_experiment(
    tag: str,
    pipeline: str,
    n: int,
    max_face: int,
    mod: int,
    shard_list: List[int],
    workers: int,
    budget_remaining_cpu_sec: List[float],
) -> Dict[str, Any]:
    """Run a sharded experiment with JSONL checkpointing and hard CPU budget enforcement."""
    ckpt_path = CKPT_DIR / f"{tag}.jsonl"
    done_map = _load_ckpt(ckpt_path)
    pending = [r for r in shard_list if r not in done_map]

    t0 = time.monotonic()
    completion_status = "complete"

    if pending:
        print(
            f"[{tag}] running {len(pending)}/{len(shard_list)} pending shards "
            f"(pipeline={pipeline}, n={n}, f={max_face}, mod={mod}, workers={workers}, "
            f"budget_rem={budget_remaining_cpu_sec[0]/3600.0:.3f} CPU-h)",
            flush=True,
        )
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            in_flight: Dict[concurrent.futures.Future[Dict[str, Any]], int] = {}
            idx = 0
            while idx < len(pending) or in_flight:
                while idx < len(pending) and len(in_flight) < workers:
                    if budget_remaining_cpu_sec[0] <= 0:
                        completion_status = "budget_capped"
                        break
                    res_id = pending[idx]
                    idx += 1
                    fut = ex.submit(run_single_pipe, pipeline, n, max_face, (res_id, mod), None)
                    in_flight[fut] = res_id

                if not in_flight:
                    break

                done_futs, _ = concurrent.futures.wait(
                    in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
                )
                for fut in done_futs:
                    res_id = in_flight.pop(fut)
                    rec = fut.result()
                    done_map[res_id] = rec
                    _append_ckpt(ckpt_path, rec)
                    budget_remaining_cpu_sec[0] -= rec["total_cpu_sec"]
                if completion_status == "budget_capped" and not in_flight:
                    break
    else:
        print(f"[{tag}] all {len(shard_list)} shards loaded from checkpoint", flush=True)

    wall = time.monotonic() - t0
    records = [done_map[r] for r in shard_list if r in done_map]
    is_full = (len(shard_list) == mod and len(records) == mod)
    if len(records) < len(shard_list):
        completion_status = "budget_capped"

    summary = summarize_shards(records, mod, is_full, wall, workers, completion_status)
    obs = summary["observed"]
    if is_full:
        print(
            f"[{tag}] DONE exact_full: pass_all={obs['pass_all']} tot_cpu={obs['total_cpu_sec']:.2f}s "
            f"({obs['total_cpu_hours']:.4f}h) wall={obs['wall_sec']:.2f}s rss={obs['peak_rss_mb']:.1f}MB",
            flush=True,
        )
    else:
        est = summary["full_run_estimate"]
        print(
            f"[{tag}] DONE sample ({len(records)}/{mod}): obs_pass={obs['pass_all']} obs_cpu={obs['total_cpu_sec']:.2f}s "
            f"| est_full_cpu={est['estimated_total_cpu_hours']:.2f}h (95% CI {est['ci95_cpu_hours']}) "
            f"est_surv={est['estimated_survivors']:.0f} max/med={summary['shard_skew_cpu_sec']['max_over_median']}x",
            flush=True,
        )
    return summary


def run_n13_phase(budget_rem: List[float]) -> Dict[str, Any]:
    """Run exact single-process E0/E1/E2/E2_P1/E3 on n=13 (f=6,7) + graph-level parity on f=7."""
    out: Dict[str, Any] = {"runs": {}, "canonical_parity_f7": {}}
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        emitted_f7: Dict[str, Path] = {}
        for max_face in (6, 7):
            e0_cpu = None
            for pipe in ("E0", "E1", "E2", "E2_P1", "E3"):
                emit = (tmp / f"{pipe}_n13_f7.pc") if (max_face == 7 and pipe in ("E1", "E2", "E3")) else None
                rec = run_single_pipe(pipe, 13, max_face, shard=None, emit_path=emit)
                budget_rem[0] -= rec["total_cpu_sec"]
                if pipe == "E0":
                    e0_cpu = rec["total_cpu_sec"]
                rec["speedup_vs_e0_total_cpu"] = round(e0_cpu / rec["total_cpu_sec"], 3) if e0_cpu else 1.0
                key = f"n13_f{max_face}_{pipe}"
                out["runs"][key] = rec
                if emit is not None:
                    emitted_f7[pipe] = emit
                print(
                    f"[n13 f={max_face} {pipe:5s}] in={rec['input_to_filter']:>8d} pass={rec['pass_all']:>6d} "
                    f"gen={rec['gen_cpu_sec']:6.2f}s flt={rec['filter_cpu_sec']:6.3f}s tot={rec['total_cpu_sec']:6.2f}s "
                    f"wall={rec['wall_sec']:6.2f}s sp={rec['speedup_vs_e0_total_cpu']:.2f}x",
                    flush=True,
                )
            # Assert exact parity across all pipelines
            counts = {out["runs"][f"n13_f{max_face}_{p}"]["pass_all"] for p in ("E0", "E1", "E2", "E2_P1", "E3")}
            assert len(counts) == 1, f"n=13 f={max_face} count mismatch: {counts}"

        # Graph-by-graph canonical parity on n=13 f=7 (14,271 survivors)
        for cand in ("E2", "E3"):
            cmp_res = cmp_mod.compare_files(emitted_f7["E1"], emitted_f7[cand])
            assert cmp_res["exact_match"] is True, f"n=13 f=7 canonical mismatch E1 vs {cand}: {cmp_res}"
            out["canonical_parity_f7"][f"E1_vs_{cand}"] = cmp_res
            print(
                f"[n13 f=7 canonical parity] E1 vs {cand}: exact_match={cmp_res['exact_match']} "
                f"n={cmp_res['ref_total']} sha256={cmp_res['ref_canonical_sha256'][:16]}",
                flush=True,
            )

    (CKPT_DIR / "phase_n13.json").parent.mkdir(parents=True, exist_ok=True)
    (CKPT_DIR / "phase_n13.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    return out


def run_n14_phase(workers: int, budget_rem: List[float]) -> Dict[str, Any]:
    """Run exact full n=14 (mod=20 shards) across E0/E1/E2/E2_P1/E3 for f=7 and E2_P1 for f=6."""
    mod = 20
    shards = list(range(mod))
    out: Dict[str, Any] = {}
    for pipe in ("E0", "E1", "E2", "E2_P1", "E3"):
        tag = f"n14_f7_{pipe}"
        out[tag] = run_sharded_experiment(tag, pipe, 14, 7, mod, shards, workers, budget_rem)

    counts_f7 = {out[f"n14_f7_{p}"]["observed"]["pass_all"] for p in ("E0", "E1", "E2", "E2_P1", "E3")}
    assert len(counts_f7) == 1, f"n=14 f=7 count mismatch: {counts_f7}"

    e0_cpu = out["n14_f7_E0"]["observed"]["total_cpu_sec"]
    for pipe in ("E0", "E1", "E2", "E2_P1", "E3"):
        c = out[f"n14_f7_{pipe}"]["observed"]["total_cpu_sec"]
        out[f"n14_f7_{pipe}"]["speedup_vs_e0_total_cpu"] = round(e0_cpu / c, 3)

    # Also exact n=14 f=6 with E2_P1
    out["n14_f6_E2_P1"] = run_sharded_experiment("n14_f6_E2_P1", "E2_P1", 14, 6, mod, shards, workers, budget_rem)
    assert out["n14_f6_E2_P1"]["observed"]["pass_all"] == 120808

    (CKPT_DIR / "phase_n14.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    return out


def run_n15_sample_phase(workers: int, budget_rem: List[float]) -> Dict[str, Any]:
    """Run reproducible 20-shard stratified sample of n=15 (mod=200) with E2 for f=7."""
    mod = 200
    shards = [i * 10 for i in range(20)]  # 0, 10, ..., 190
    res = run_sharded_experiment("n15_f7_E2_sample20of200", "E2", 15, 7, mod, shards, workers, budget_rem)
    (CKPT_DIR / "phase_n15_sample.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    return res


def run_n15_full_phase(workers: int, budget_rem: List[float]) -> Dict[str, Any]:
    """Run full exact n=15 (mod=200) with E2 for f=7 (reusing any sample checkpoints!)."""
    full_tag = "n15_f7_E2_full200"
    full_ckpt = CKPT_DIR / f"{full_tag}.jsonl"
    samp_ckpt = CKPT_DIR / "n15_f7_E2_sample20of200.jsonl"
    if not full_ckpt.exists() and samp_ckpt.exists():
        full_ckpt.parent.mkdir(parents=True, exist_ok=True)
        full_ckpt.write_text(samp_ckpt.read_text(encoding="utf-8"), encoding="utf-8")

    res = run_sharded_experiment(full_tag, "E2", 15, 7, 200, list(range(200)), workers, budget_rem)
    (CKPT_DIR / "phase_n15_full.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    return res


def run_n16_sample_phase(workers: int, budget_rem: List[float]) -> Dict[str, Any]:
    """Run reproducible 20-shard stratified sample of n=16 (mod=1000) with E2 for f=7."""
    mod = 1000
    shards = [i * 50 for i in range(20)]  # 0, 50, ..., 950
    res = run_sharded_experiment("n16_f7_E2_sample20of1000", "E2", 16, 7, mod, shards, workers, budget_rem)
    (CKPT_DIR / "phase_n16_sample.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    return res


def run_n17_sample_phase(workers: int, budget_rem: List[float]) -> Dict[str, Any]:
    """Run reproducible 20-shard stratified sample of n=17 (mod=10000) with E2 for f=7."""
    mod = 10000
    shards = [i * 500 for i in range(20)]  # 0, 500, ..., 9500
    res = run_sharded_experiment("n17_f7_E2_sample20of10000", "E2", 17, 7, mod, shards, workers, budget_rem)
    (CKPT_DIR / "phase_n17_sample.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    return res


def assemble_results() -> Dict[str, Any]:
    """Consolidate all completed phase JSONs into results/m6d_scaling_pilot.json."""
    phases: Dict[str, Any] = {}
    for name in ("n13", "n14", "n15_sample", "n15_full", "n16_sample", "n17_sample"):
        p = CKPT_DIR / f"phase_{name}.json"
        if p.exists():
            phases[name] = json.loads(p.read_text(encoding="utf-8"))

    # Sum observed CPU hours across all phases (avoiding double-counting n15_sample inside n15_full)
    total_cpu_sec = 0.0
    if "n13" in phases:
        total_cpu_sec += sum(r["total_cpu_sec"] for r in phases["n13"]["runs"].values())
    if "n14" in phases:
        total_cpu_sec += sum(r["observed"]["total_cpu_sec"] for r in phases["n14"].values())
    if "n15_full" in phases:
        total_cpu_sec += phases["n15_full"]["observed"]["total_cpu_sec"]
    elif "n15_sample" in phases:
        total_cpu_sec += phases["n15_sample"]["observed"]["total_cpu_sec"]
    if "n16_sample" in phases:
        total_cpu_sec += phases["n16_sample"]["observed"]["total_cpu_sec"]
    if "n17_sample" in phases:
        total_cpu_sec += phases["n17_sample"]["observed"]["total_cpu_sec"]

    payload = {
        "mission": "tammes-17-M6d",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
        },
        "compute_accounting": {
            "total_observed_cpu_sec": round(total_cpu_sec, 2),
            "total_observed_cpu_hours": round(total_cpu_sec / 3600.0, 4),
            "budget_cap_cpu_hours": 10.0,
            "within_budget": (total_cpu_sec / 3600.0) <= 10.0,
        },
        "phases": phases,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(
        f"[assemble] wrote {RESULTS_PATH} "
        f"(total_observed_cpu={payload['compute_accounting']['total_observed_cpu_hours']:.4f} CPU-h)",
        flush=True,
    )
    return payload


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Run M6d Track E scaling pilot.")
    parser.add_argument(
        "--phase",
        choices=["n13", "n14", "n15-sample", "n15-full", "n16-sample", "n17-sample", "assemble", "all"],
        required=True,
    )
    parser.add_argument("--workers", type=int, default=10, help="Parallel worker threads.")
    parser.add_argument("--max-cpu-hours", type=float, default=8.0, help="Hard CPU-hour cap for this invocation.")
    args = parser.parse_args(argv)

    if args.max_cpu_hours > 10.0:
        parser.error("--max-cpu-hours must not exceed 10.0")

    budget_rem = [args.max_cpu_hours * 3600.0]

    if args.phase in ("n13", "all"):
        run_n13_phase(budget_rem)
    if args.phase in ("n14", "all"):
        run_n14_phase(args.workers, budget_rem)
    if args.phase in ("n15-sample", "all"):
        run_n15_sample_phase(args.workers, budget_rem)
    if args.phase == "n15-full":
        run_n15_full_phase(args.workers, budget_rem)
    if args.phase in ("n16-sample", "all"):
        run_n16_sample_phase(args.workers, budget_rem)
    if args.phase in ("n17-sample", "all"):
        run_n17_sample_phase(args.workers, budget_rem)
    if args.phase in ("assemble", "all"):
        assemble_results()

    return 0


if __name__ == "__main__":
    sys.exit(main())
