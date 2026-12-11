#!/usr/bin/env python3
"""Bounded M6c measurement pilot (`n = 9..14`, <= 1.0 CPU-hour).

Streams `build/plantri_md5 -p -f7 <n>` directly into `build/independent_class_filter_m6 --max-face both --json`
so both `max_face = 6` (upper regime B1) and `max_face = 7` (full M5 fallback) are measured from the
exact same input stream in a single pass with zero intermediate `.pc` disk storage.

Records per-stratum:
- n, k = 17 - n, max_face in {6, 7}
- input graph count, baseline_geom, baseline (with M5 rattler rule k>0 => f6+f7>=1)
- individual pass counts for A1 (A1(i) edge, A1(ii) tri), A3, A4, combined pass_all
- 8-cell Venn breakdown for (A1, A3, A4) overlap analysis
- C1a integer Euler identity anomaly count (must be 0)
- reduction rates (omitted / null if denominator == 0)
- separate generation CPU time and filter CPU time
- status: COMPLETED or BUDGET_TRUNCATED
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from verify_danzer17_m6_regression import verify_danzer17_regression  # noqa: E402

PLANTRI_MD5 = REPO_ROOT / "build" / "plantri_md5"
FILTER_M6 = REPO_ROOT / "build" / "independent_class_filter_m6"
DEFAULT_OUT = REPO_ROOT / "results" / "m6_pruning_pilot.json"

THEOREM_MAPPING = [
    {
        "track": "A1(i)",
        "c_predicate": "deg[v]==3 => neighbor_edges(v) <= 1",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.admissible_deg3_neighbor_at_most_one_edge",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6Pruning.lean",
    },
    {
        "track": "A1(ii)",
        "c_predicate": "deg[v]==3 => inc_f[v][3] <= 1",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.admissible_deg3_at_most_one_triangle",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6Pruning.lean",
    },
    {
        "track": "A3",
        "c_predicate": "for every 4-face boundary edge (a,b), !(deg[a]==5 && deg[b]==5)",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.no_adjacent_deg5_in_rhombus",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6Pruning.lean",
    },
    {
        "track": "A4",
        "c_predicate": "if inc_f[v][3]+inc_f[v][4]==deg[v], require inc_f[v][3]+2*inc_f[v][4] > 5",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.no_tri_quad_only_vertex_of_weight_le_five",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6Pruning.lean",
        "corollaries": "TammesContactGraphs.GlobalOpt.forbidden_local_patterns_A4",
    },
    {
        "track": "B1",
        "c_predicate": "stratification into --max-face 6 (d >= 2pi/7) vs --max-face 7 (full fallback)",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.tammes17_interval_split_two_pi_div_seven",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6IntervalAndEuler.lean",
    },
    {
        "track": "C1a",
        "c_predicate": "exact Z Euler-degree-face consistency audit (not a pruning rule)",
        "lean_theorem": "TammesContactGraphs.GlobalOpt.activeMap_euler_degree_face_identities",
        "lean_module": "TammesContactGraphs/GlobalOpt/M6IntervalAndEuler.lean",
    },
]


def _reduction_rate(baseline: int, passed: int) -> float | None:
    if baseline <= 0:
        return None
    return round(1.0 - (passed / baseline), 6)


def _enrich_stratum(st: dict) -> dict:
    b = st["baseline"]
    out = dict(st)
    out["reduction_a1_edge"] = _reduction_rate(b, st["pass_a1_edge"])
    out["reduction_a1_tri"] = _reduction_rate(b, st["pass_a1_tri"])
    out["reduction_a1"] = _reduction_rate(b, st["pass_a1"])
    out["reduction_a3"] = _reduction_rate(b, st["pass_a3"])
    out["reduction_a4"] = _reduction_rate(b, st["pass_a4"])
    out["reduction_all"] = _reduction_rate(b, st["pass_all"])
    # Overlap diagnostics from venn_a1_a3_a4 (bit0=A1, bit1=A3, bit2=A4)
    v = st["venn_a1_a3_a4"]
    out["eliminated_by_only_a1"] = v[6]  # fails A1, passes A3 & A4
    out["eliminated_by_only_a3"] = v[5]  # fails A3, passes A1 & A4
    out["eliminated_by_only_a4"] = v[3]  # fails A4, passes A1 & A3
    out["eliminated_by_multiple"] = v[0] + v[1] + v[2] + v[4]
    return out


def run_layer(n: int, remaining_cpu_budget_sec: float) -> dict:
    """Stream `plantri_md5 -p -f7 n | independent_class_filter_m6 --max-face both --k (17-n) --json`."""
    k = 17 - n
    t0 = time.monotonic()

    gen_proc = subprocess.Popen(
        [str(PLANTRI_MD5), "-p", "-f7", str(n)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert gen_proc.stdout is not None
    flt_proc = subprocess.Popen(
        [str(FILTER_M6), "--max-face", "both", "--k", str(k), "--json"],
        stdin=gen_proc.stdout,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    # Close parent's copy of gen_proc.stdout so flt_proc receives EOF cleanly
    gen_proc.stdout.close()

    truncated = False
    # Poll with wall-clock guard (since serial single-core, wall_sec >= max(gen_cpu, flt_cpu),
    # and combined CPU <= 2 * wall_sec; use a conservative wall guard = remaining_cpu_budget_sec).
    wall_limit = max(5.0, remaining_cpu_budget_sec)
    while True:
        if flt_proc.poll() is not None and gen_proc.poll() is not None:
            break
        if (time.monotonic() - t0) > wall_limit:
            truncated = True
            gen_proc.terminate()
            flt_proc.terminate()
            try:
                gen_proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                gen_proc.kill()
            try:
                flt_proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                flt_proc.kill()
            break
        time.sleep(0.1)

    wall_sec = time.monotonic() - t0
    _, gen_err = gen_proc.communicate()
    flt_out, flt_err = flt_proc.communicate()

    gen_stderr_str = gen_err.decode("utf-8", errors="replace").strip().replace(str(REPO_ROOT) + "/", "")
    flt_stderr_str = flt_err.decode("utf-8", errors="replace").strip().replace(str(REPO_ROOT) + "/", "")

    # Parse plantri's reported CPU time from stderr (e.g. "cpu=12.34 sec")
    gen_cpu_sec = None
    m_cpu = re.search(r"cpu=([0-9.]+)\s*sec", gen_stderr_str)
    if m_cpu:
        gen_cpu_sec = float(m_cpu.group(1))

    if truncated or gen_proc.returncode != 0 or flt_proc.returncode != 0:
        return {
            "n": n,
            "k": k,
            "status": "BUDGET_TRUNCATED" if truncated else "ERROR",
            "wall_sec": round(wall_sec, 4),
            "gen_cpu_sec": gen_cpu_sec if gen_cpu_sec is not None else round(wall_sec, 4),
            "filter_cpu_sec": None,
            "gen_returncode": gen_proc.returncode,
            "filter_returncode": flt_proc.returncode,
            "gen_stderr": gen_stderr_str,
            "filter_stderr": flt_stderr_str,
            "strata": {},
        }

    parsed = json.loads(flt_out.decode("utf-8"))
    filter_cpu_sec = float(parsed["filter_cpu_sec"])
    if gen_cpu_sec is None:
        gen_cpu_sec = max(0.0, wall_sec - filter_cpu_sec)

    strata = {
        key: _enrich_stratum(val) for key, val in parsed["strata"].items()
    }

    return {
        "n": n,
        "k": k,
        "status": "COMPLETED",
        "total_input_md5_f7": parsed["total_input"],
        "inc_sum_anomalies": parsed["inc_sum_anomalies"],
        "wall_sec": round(wall_sec, 4),
        "gen_cpu_sec": round(gen_cpu_sec, 4),
        "filter_cpu_sec": round(filter_cpu_sec, 6),
        "total_cpu_sec": round(gen_cpu_sec + filter_cpu_sec, 4),
        "gen_stderr": gen_stderr_str,
        "strata": strata,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--min-n", type=int, default=9)
    ap.add_argument("--max-n", type=int, default=14)
    ap.add_argument("--budget-cpu-sec", type=float, default=3300.0,
                    help="Cumulative CPU budget cap in seconds (default 3300s < 1.0 CPU-h)")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = ap.parse_args()

    if args.max_n > 14:
        print("ERROR: M6c pilot is strictly bounded to n <= 14 (n=15..17 prohibited).", file=sys.stderr)
        return 2

    danzer = verify_danzer17_regression(FILTER_M6)

    layers = []
    cum_cpu = 0.0
    for n in range(args.min_n, args.max_n + 1):
        rem = args.budget_cpu_sec - cum_cpu
        if rem <= 5.0:
            layers.append({
                "n": n,
                "k": 17 - n,
                "status": "BUDGET_TRUNCATED",
                "reason": "remaining cumulative CPU budget exhausted before layer start",
                "strata": {},
            })
            continue
        print(f"[M6c pilot] Running n={n} (k={17 - n}), remaining budget={rem:.1f}s ...", flush=True)
        res = run_layer(n, rem)
        layers.append(res)
        layer_cpu = res.get("total_cpu_sec") or res.get("gen_cpu_sec") or res.get("wall_sec", 0.0)
        cum_cpu += layer_cpu
        if res["status"] == "COMPLETED":
            s6 = res["strata"]["max_face_6"]
            s7 = res["strata"]["max_face_7"]
            print(
                f"  -> COMPLETED n={n}: input={res['total_input_md5_f7']} "
                f"f6({s6['baseline']}->{s6['pass_all']}, red={s6['reduction_all']}) "
                f"f7({s7['baseline']}->{s7['pass_all']}, red={s7['reduction_all']}) "
                f"gen_cpu={res['gen_cpu_sec']}s flt_cpu={res['filter_cpu_sec']}s",
                flush=True,
            )
        else:
            print(f"  -> {res['status']} n={n} after wall={res.get('wall_sec')}s", flush=True)

    report = {
        "mission": "tammes-17-M6c",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python": platform.python_version(),
        },
        "generator": {
            "binary": "plantri 5.8 + scripts/plantri_md5_plugin.c",
            "source_sha256": "e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8",
            "flags": "-p -f7",
            "completeness_note": "plantri_md5_plugin.c hooks only output-time FILTER (degree[i] <= 5) without altering the plantri -p -f7 search tree. Enumerator completeness of plantri itself is not formally proved in Lean.",
        },
        "theorem_mapping": THEOREM_MAPPING,
        "danzer17_regression": danzer,
        "budget_cpu_sec": args.budget_cpu_sec,
        "cumulative_cpu_sec": round(cum_cpu, 4),
        "layers": layers,
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"[M6c pilot] Wrote {args.out} (cumulative_cpu_sec={cum_cpu:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
