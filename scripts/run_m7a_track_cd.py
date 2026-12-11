#!/usr/bin/env python3
"""Track C: Paired Soundness-Repaired Baseline & Exact Graph-Level Diff (M7a).

Compares on 100% identical cached E2 survivor streams (`build/m6f_cache/`):
  1. hist_m6f_pf63      : pre-fix M6f binary (`build/m2_v2_m6f_hist --poly-flags 63`)
  2. fixed_pf47_noP3    : P3-fixed binary with P3 disabled (`--poly-flags 47`)
  3. fixed_pf31_noP4    : P3-fixed binary with P4 disabled (`--poly-flags 31`)
  4. fixed_pf63_repaired: P3-fixed binary with all M6f flags (`--poly-flags 63`)

Computes exact graph-level diff (revoked_refutations vs newly_refuted) between
hist_m6f_pf63 and fixed_pf63_repaired using canonical planar_code record hashing,
cross-verifies all sampled repaired certificates with the fixed 128-bit MPFR
verifier, and saves residual graphs (uncertified + unresolved + feasible) for Track D.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = REPO_ROOT / "build"
CACHE_DIR = BUILD_DIR / "m6f_cache"
OUT_DIR = BUILD_DIR / "m7a_track_cd"
CERT_DIR = OUT_DIR / "certs"
RESID_DIR = OUT_DIR / "residuals"

HIST_BIN = BUILD_DIR / "m2_v2_m6f_hist"
FIXED_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
VERIFIER_BIN = BUILD_DIR / "verify_m2_strict_mpfr"

PLANAR_HEADER = b">>planar_code<<"
WORKERS = 10

STRATA = [
    ("n13_full", 13, 1, [0], 50),
    ("n14_full", 14, 20, list(range(20)), 500),
    ("n15_sample", 15, 200, [i * 20 for i in range(10)], 500),
    ("n16_sample", 16, 1000, [i * 100 for i in range(10)], 1000),
    ("n17_dev_sample", 17, 10000, [i * 1000 for i in range(10)], 500),
    ("n17_holdout_sample", 17, 10000, [500 + i * 1000 for i in range(10)], 500),
]

VARIANTS = [
    ("hist_m6f_pf63", HIST_BIN, 63, True, False),
    ("fixed_pf47_noP3", FIXED_BIN, 47, False, False),
    ("fixed_pf31_noP4", FIXED_BIN, 31, False, False),
    ("fixed_pf63_repaired", FIXED_BIN, 63, True, True),
]


def parse_planar_records(pc_path: Path) -> List[bytes]:
    if not pc_path.exists():
        return []
    data = pc_path.read_bytes()
    if not data:
        return []
    pos = len(PLANAR_HEADER) if data.startswith(PLANAR_HEADER) else 0
    recs = []
    n_bytes = len(data)
    while pos < n_bytes:
        start = pos
        n = data[pos]
        pos += 1
        zeros = 0
        while zeros < n and pos < n_bytes:
            if data[pos] == 0:
                zeros += 1
            pos += 1
        recs.append(data[start:pos])
    return recs


def run_one_shard(
    bin_path: Path,
    poly_flags: int,
    pc_path: Path,
    cert_path: Path | None,
    cert_every: int,
    dump_prefix: Path | None,
) -> dict:
    cmd = [str(bin_path), "--poly-flags", str(poly_flags), "--max-bnb-nodes", "128"]
    if cert_path is not None and cert_every > 0:
        cmd.extend(["--certs-out", str(cert_path), "--cert-sample-every", str(cert_every)])
    if dump_prefix is not None:
        cmd.extend([
            "--uncert-out", f"{dump_prefix}_uncert.jsonl",
            "--unresolved-out", f"{dump_prefix}_unresolved.jsonl",
            "--feasible-out", f"{dump_prefix}_feasible.jsonl",
        ])
    with open(pc_path, "rb") as fp:
        proc = subprocess.run(cmd, stdin=fp, capture_output=True, check=True)
    res = json.loads(proc.stdout.decode("utf-8"))
    if not res["conservation_ok"] or res["outcomes"]["error"] != 0:
        raise RuntimeError(f"Conservation/error failure on {bin_path.name} {pc_path.name}: {res}")
    return res


def parse_jsonl_keys(jsonl_path: Path, shard_id: int) -> Set[Tuple[int, int]]:
    keys: Set[Tuple[int, int]] = set()
    if not jsonl_path.exists():
        return keys
    with open(jsonl_path, "r", encoding="utf-8") as fp:
        for line in fp:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            keys.add((shard_id, int(obj["idx"])))
    return keys


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    RESID_DIR.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    total_cpu_sec = 0.0
    strata_report = {}

    for stratum, n, mod, shards, cert_every in STRATA:
        print(f"[Track C] Stratum {stratum} (n={n}, {len(shards)}/{mod} shards)...", flush=True)
        pc_paths = [CACHE_DIR / f"{stratum}_r{r}_m{mod}.pc" for r in shards]
        var_out = {}
        resid_keys: Dict[str, Set[Tuple[int, int]]] = {}

        for vname, bin_path, pf, dump_resid, do_certs in VARIANTS:
            cert_paths = [CERT_DIR / f"{stratum}_{vname}_r{r}.jsonl" for r in shards] if do_certs else [None] * len(shards)
            dump_prefixes = [RESID_DIR / f"{stratum}_{vname}_r{r}" for r in shards] if dump_resid else [None] * len(shards)

            def _worker(i: int) -> dict:
                return run_one_shard(bin_path, pf, pc_paths[i], cert_paths[i], cert_every if do_certs else 0, dump_prefixes[i])

            with concurrent.futures.ThreadPoolExecutor(max_workers=min(WORKERS, len(shards))) as ex:
                m2_list = list(ex.map(_worker, range(len(shards))))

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
            cpu_s = sum(float(m["cpu_sec"]) for m in m2_list)
            total_cpu_sec += cpu_s

            mpfr_verify = None
            if do_certs:
                comb = CERT_DIR / f"{stratum}_{vname}_combined.jsonl"
                with open(comb, "wb") as out_fp:
                    for cp in cert_paths:
                        if cp is not None and cp.exists():
                            out_fp.write(cp.read_bytes())
                proc = subprocess.run([str(VERIFIER_BIN), str(comb)], capture_output=True, check=True)
                mpfr_verify = json.loads(proc.stdout.decode("utf-8"))
                if mpfr_verify["failed"] != 0:
                    raise RuntimeError(f"HARD STOP: Repaired MPFR verify failed on {stratum}/{vname}: {mpfr_verify}")

            if dump_resid:
                keys: Set[Tuple[int, int]] = set()
                for idx_s, pref in enumerate(dump_prefixes):
                    for kind in ("uncert", "unresolved", "feasible"):
                        keys |= parse_jsonl_keys(Path(f"{pref}_{kind}.jsonl"), shards[idx_s])
                resid_keys[vname] = keys

            var_out[vname] = {
                "poly_flags": pf,
                "total_input": tot_in,
                "outcomes": outcomes,
                "certified_rate": round(outcomes["certified_refutation"] / tot_in, 6) if tot_in else 0.0,
                "stages": {
                    "S1": s1, "S2": s2, "S3_rigid": s3r, "S3_tree": s3t, "S3_capped": s3c,
                },
                "cpu_sec": round(cpu_s, 4),
                "strict_mpfr_verification": mpfr_verify,
            }

        # Exact graph-level diff between hist_m6f_pf63 and fixed_pf63_repaired
        hist_unc = resid_keys["hist_m6f_pf63"]
        fix_unc = resid_keys["fixed_pf63_repaired"]
        revoked = len(fix_unc - hist_unc)       # certified in hist, NOT certified in fixed
        newly_refuted = len(hist_unc - fix_unc) # NOT certified in hist, certified in fixed
        net_delta_cert = var_out["fixed_pf63_repaired"]["outcomes"]["certified_refutation"] - var_out["hist_m6f_pf63"]["outcomes"]["certified_refutation"]
        assert (newly_refuted - revoked) == net_delta_cert, (
            f"Diff mismatch on {stratum}: newly({newly_refuted}) - revoked({revoked}) != net({net_delta_cert})"
        )

        diff_summary = {
            "revoked_refutations": revoked,
            "newly_refuted": newly_refuted,
            "net_delta_certified": net_delta_cert,
            "hist_s3_tree": var_out["hist_m6f_pf63"]["stages"]["S3_tree"],
            "fixed_s3_tree": var_out["fixed_pf63_repaired"]["stages"]["S3_tree"],
        }
        print(
            f"  {stratum} (in={var_out['fixed_pf63_repaired']['total_input']}): "
            f"hist={var_out['hist_m6f_pf63']['certified_rate']*100:.2f}% | "
            f"noP3={var_out['fixed_pf47_noP3']['certified_rate']*100:.2f}% | "
            f"noP4={var_out['fixed_pf31_noP4']['certified_rate']*100:.2f}% | "
            f"fixed={var_out['fixed_pf63_repaired']['certified_rate']*100:.2f}% | "
            f"diff(revoked={revoked}, newly={newly_refuted}, net={net_delta_cert:+d}) | "
            f"MPFR={var_out['fixed_pf63_repaired']['strict_mpfr_verification']['passed']}/"
            f"{var_out['fixed_pf63_repaired']['strict_mpfr_verification']['total_checked']} PASS",
            flush=True,
        )
        strata_report[stratum] = {
            "n": n,
            "mod": mod,
            "shards": shards,
            "variants": var_out,
            "p3_fix_graph_level_diff": diff_summary,
        }

    out_json = {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "total_cpu_sec": round(total_cpu_sec, 3),
        "total_cpu_hours": round(total_cpu_sec / 3600.0, 5),
        "wall_sec": round(time.perf_counter() - t0, 2),
        "strata": strata_report,
    }
    out_path = OUT_DIR / "track_c_paired_baseline.json"
    out_path.write_text(json.dumps(out_json, indent=2), encoding="utf-8")
    print(f"[Track C] Done in {out_json['wall_sec']}s wall ({out_json['total_cpu_sec']}s CPU). Wrote {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
