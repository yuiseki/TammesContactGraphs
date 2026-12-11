#!/usr/bin/env python3
"""Platform-independent Stage 0 CPU accounting ledger, validator, reporter, and preflight CLI.

Architectural layers separated by this module:
  1. Resource measurement  -> handled by OS-specific wrappers (systemd cgroup v2 on Linux,
                              scripts/run_measured.py via RUSAGE_CHILDREN on Linux/macOS).
  2. Resource enforcement  -> environment-specific (Linux shared cgroup slice vs. macOS
                              advisory LEAN_NUM_THREADS / soft limits).
  3. Accounting (here)     -> portable, Git-tracked normalized JSON ledger
                              (results/stage0_cpu_ledger.json) with deduplication of
                              superseded snapshots and explicit unmeasured gaps.
  4. Budget policy (here)  -> Stage 0 shared 10.0 CPU-h cap, M6 5.0 CPU-h preflight check,
                              and strict separation of GitHub Actions CI from local budget.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import pathlib
import re
import sys
import tempfile
import uuid
from typing import Any, Dict, List, Optional, Tuple

SCHEMA_VERSION = 1

VALID_RECORD_KINDS = ("run", "cumulative_snapshot", "unmeasured_gap")
VALID_BUDGET_CATEGORIES = ("local_stage0", "github_actions_ci")
VALID_PLATFORMS = ("linux", "macos", "github_actions")
VALID_MEASUREMENT_STATUSES = (
    "measured",
    "estimated",
    "mixed_measured_and_estimated",
    "unmeasured",
)

DEFAULT_POLICY: Dict[str, float] = {
    "stage0_shared_cap_cpu_hours": 10.0,
    "stage0_shared_cap_cpu_seconds": 36000.0,
    "stage0_linux_watchdog_cpu_seconds": 35400.0,
    "m6_lean_cap_cpu_hours": 4.0,
    "m6_pilot_cap_cpu_hours": 1.0,
    "m6_total_cap_cpu_hours": 5.0,
}

# Patterns that must never appear in Git-tracked ledger records.
_FORBIDDEN_PATH_PATTERNS = (
    re.compile(r"(?:^|[\s'\"=])/(?:Users|home|root)/[^\s'\"`]+"),
    re.compile(r"[A-Za-z]:\\Users\\[^\s'\"`]+"),
)

# Preflight exit codes (distinct for automated callers & tests).
EXIT_APPROVED = 0
EXIT_INVALID_LEDGER = 2
EXIT_BLOCKED_UNCERTAIN = 3
EXIT_BLOCKED_INSUFFICIENT = 4


class LedgerValidationError(ValueError):
    """Raised when a Stage 0 ledger violates schema, integrity, or hygiene rules."""


def normalize_platform(raw: str) -> str:
    lowered = raw.strip().lower()
    if lowered in ("darwin", "macos", "osx"):
        return "macos"
    if lowered in ("linux", "linux2"):
        return "linux"
    if lowered in ("github_actions", "github-actions", "gha"):
        return "github_actions"
    return lowered


def sanitize_command(cmd: Optional[List[str]]) -> Optional[List[str]]:
    """Strip local home/repo absolute path prefixes from command arguments."""
    if cmd is None:
        return None
    home = str(pathlib.Path.home())
    cwd = str(pathlib.Path.cwd())
    sanitized: List[str] = []
    for arg in cmd:
        s = str(arg)
        if cwd and s.startswith(cwd + "/"):
            s = s[len(cwd) + 1 :]
        elif cwd and s == cwd:
            s = "."
        elif home and s.startswith(home + "/"):
            s = "~/" + s[len(home) + 1 :]
        sanitized.append(s)
    return sanitized


def _check_no_local_paths(value: Any, path_label: str, errors: List[str]) -> None:
    if isinstance(value, str):
        for pat in _FORBIDDEN_PATH_PATTERNS:
            if pat.search(value):
                errors.append(
                    f"{path_label}: contains forbidden local absolute path pattern"
                )
                return
    elif isinstance(value, list):
        for idx, item in enumerate(value):
            _check_no_local_paths(item, f"{path_label}[{idx}]", errors)
    elif isinstance(value, dict):
        for k, v in value.items():
            _check_no_local_paths(v, f"{path_label}.{k}", errors)


def _is_nonneg_number(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and val >= 0.0


def validate_ledger(data: Any) -> List[str]:
    """Validate a parsed ledger object. Returns a list of error strings (empty = valid)."""
    errors: List[str] = []
    if not isinstance(data, dict):
        return ["Ledger root must be a JSON object."]

    if data.get("schema_version") != SCHEMA_VERSION:
        errors.append(
            f"schema_version must be {SCHEMA_VERSION}, got {data.get('schema_version')!r}"
        )

    policy = data.get("policy")
    if not isinstance(policy, dict):
        errors.append("policy must be an object.")
    else:
        for key in (
            "stage0_shared_cap_cpu_hours",
            "stage0_shared_cap_cpu_seconds",
            "m6_total_cap_cpu_hours",
        ):
            if not _is_nonneg_number(policy.get(key)) or float(policy[key]) <= 0.0:
                errors.append(f"policy.{key} must be a positive number.")

    records = data.get("records")
    if not isinstance(records, list):
        errors.append("records must be a list.")
        return errors

    seen_ids: Dict[str, Dict[str, Any]] = {}
    for idx, rec in enumerate(records):
        prefix = f"records[{idx}]"
        if not isinstance(rec, dict):
            errors.append(f"{prefix}: record must be a JSON object.")
            continue

        run_id = rec.get("run_id")
        if not isinstance(run_id, str) or not run_id.strip():
            errors.append(f"{prefix}.run_id must be a non-empty string.")
        elif run_id in seen_ids:
            errors.append(f"{prefix}.run_id {run_id!r} is duplicated.")
        else:
            seen_ids[run_id] = rec

        kind = rec.get("record_kind")
        if kind not in VALID_RECORD_KINDS:
            errors.append(
                f"{prefix}.record_kind must be one of {VALID_RECORD_KINDS}, got {kind!r}"
            )

        category = rec.get("budget_category")
        if category not in VALID_BUDGET_CATEGORIES:
            errors.append(
                f"{prefix}.budget_category must be one of {VALID_BUDGET_CATEGORIES}, got {category!r}"
            )

        platform = rec.get("platform")
        if platform not in VALID_PLATFORMS:
            errors.append(
                f"{prefix}.platform must be one of {VALID_PLATFORMS}, got {platform!r}"
            )

        status = rec.get("measurement_status")
        if status not in VALID_MEASUREMENT_STATUSES:
            errors.append(
                f"{prefix}.measurement_status must be one of {VALID_MEASUREMENT_STATUSES}, got {status!r}"
            )

        for req_str in ("measurement_method", "timestamp_utc", "mission", "step", "source"):
            val = rec.get(req_str)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{prefix}.{req_str} must be a non-empty string.")

        cpu_s = rec.get("cpu_seconds")
        if kind == "unmeasured_gap":
            if status != "unmeasured":
                errors.append(
                    f"{prefix}: unmeasured_gap must have measurement_status='unmeasured', got {status!r}"
                )
            if cpu_s is not None:
                errors.append(
                    f"{prefix}: unmeasured_gap must have cpu_seconds=null (never 0 or estimated), got {cpu_s!r}"
                )
        elif kind in ("run", "cumulative_snapshot"):
            if status == "unmeasured":
                errors.append(
                    f"{prefix}: {kind} cannot have measurement_status='unmeasured'."
                )
            if not _is_nonneg_number(cpu_s):
                errors.append(
                    f"{prefix}: {kind} must have non-negative numeric cpu_seconds, got {cpu_s!r}"
                )

        for opt_num in ("wall_seconds", "user_seconds", "sys_seconds", "includes_baseline_cpu_seconds"):
            val = rec.get(opt_num)
            if val is not None and not _is_nonneg_number(val):
                errors.append(f"{prefix}.{opt_num} must be null or a non-negative number.")

        rss = rec.get("max_rss_bytes")
        if rss is not None and (not isinstance(rss, int) or isinstance(rss, bool) or rss < 0):
            errors.append(f"{prefix}.max_rss_bytes must be null or a non-negative integer.")

        exit_code = rec.get("exit_code")
        if exit_code is not None and (not isinstance(exit_code, int) or isinstance(exit_code, bool)):
            errors.append(f"{prefix}.exit_code must be null or an integer.")

        superseded_by = rec.get("superseded_by")
        if superseded_by is not None:
            if kind != "cumulative_snapshot":
                errors.append(
                    f"{prefix}.superseded_by is only allowed on cumulative_snapshot records."
                )
            elif not isinstance(superseded_by, str) or not superseded_by.strip():
                errors.append(f"{prefix}.superseded_by must be null or a non-empty string.")

        _check_no_local_paths(rec, prefix, errors)

    # Cross-record validation for superseded_by references & cycles
    for idx, rec in enumerate(records):
        if not isinstance(rec, dict):
            continue
        sup = rec.get("superseded_by")
        if sup is None:
            continue
        run_id = rec.get("run_id")
        prefix = f"records[{idx}] ({run_id})"
        if sup == run_id:
            errors.append(f"{prefix}.superseded_by cannot reference itself.")
            continue
        target = seen_ids.get(sup)
        if target is None:
            errors.append(f"{prefix}.superseded_by references unknown run_id {sup!r}.")
            continue
        if target.get("record_kind") != "cumulative_snapshot":
            errors.append(
                f"{prefix}.superseded_by must reference a cumulative_snapshot, not {target.get('record_kind')!r}."
            )
        if target.get("platform") != rec.get("platform") or target.get(
            "budget_category"
        ) != rec.get("budget_category"):
            errors.append(
                f"{prefix}.superseded_by target {sup!r} must share platform and budget_category."
            )
        # Cycle check
        visited = {run_id}
        cur = target
        while cur is not None and cur.get("superseded_by") is not None:
            nxt_id = cur.get("superseded_by")
            if nxt_id in visited:
                errors.append(f"{prefix}.superseded_by forms a cycle involving {nxt_id!r}.")
                break
            visited.add(nxt_id)
            cur = seen_ids.get(nxt_id)

    return errors


def load_ledger(path: pathlib.Path) -> Dict[str, Any]:
    if not path.is_file():
        raise LedgerValidationError(f"Ledger file not found: {path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise LedgerValidationError(f"Invalid JSON in {path}: {exc}") from exc
    errors = validate_ledger(data)
    if errors:
        raise LedgerValidationError(
            "Ledger validation failed:\n  - " + "\n  - ".join(errors)
        )
    return data


def save_ledger_atomic(path: pathlib.Path, data: Dict[str, Any]) -> None:
    errors = validate_ledger(data)
    if errors:
        raise LedgerValidationError(
            "Refusing to write invalid ledger:\n  - " + "\n  - ".join(errors)
        )
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent)
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def append_record(path: pathlib.Path, record: Dict[str, Any]) -> Dict[str, Any]:
    """Validate and atomically append a single record to an existing ledger."""
    data = load_ledger(path)
    data["records"].append(record)
    save_ledger_atomic(path, data)
    return data


def create_empty_ledger(policy: Optional[Dict[str, float]] = None) -> Dict[str, Any]:
    return {
        "schema_version": SCHEMA_VERSION,
        "project": "TammesContactGraphs",
        "policy": dict(DEFAULT_POLICY if policy is None else policy),
        "reconciliations": [],
        "records": [],
    }


def summarize_ledger(data: Dict[str, Any]) -> Dict[str, Any]:
    """Compute platform-separated and budget-category-separated CPU accounting totals."""
    errors = validate_ledger(data)
    if errors:
        raise LedgerValidationError(
            "Cannot summarize invalid ledger:\n  - " + "\n  - ".join(errors)
        )

    policy = data["policy"]
    cap_seconds = float(policy["stage0_shared_cap_cpu_seconds"])
    cap_hours = float(policy["stage0_shared_cap_cpu_hours"])

    by_platform_local: Dict[str, Dict[str, Any]] = {}
    local_confirmed_cpu_s = 0.0
    local_measured_only_cpu_s = 0.0
    local_mixed_snapshot_cpu_s = 0.0
    local_estimated_only_cpu_s = 0.0
    local_active_run_count = 0
    local_active_snapshot_count = 0
    local_failed_run_count = 0
    local_failed_run_cpu_s = 0.0
    superseded_snapshots: List[Dict[str, Any]] = []
    unmeasured_local_gaps: List[Dict[str, Any]] = []

    gha_confirmed_cpu_s = 0.0
    gha_run_count = 0
    gha_unmeasured_gaps: List[Dict[str, Any]] = []

    def _ensure_platform(plat: str) -> Dict[str, Any]:
        if plat not in by_platform_local:
            by_platform_local[plat] = {
                "confirmed_cpu_seconds": 0.0,
                "confirmed_cpu_hours": 0.0,
                "active_runs": 0,
                "active_snapshots": 0,
                "failed_runs": 0,
                "failed_runs_cpu_seconds": 0.0,
                "superseded_snapshots": 0,
                "unmeasured_gaps": 0,
            }
        return by_platform_local[plat]

    for rec in data["records"]:
        kind = rec["record_kind"]
        cat = rec["budget_category"]
        plat = rec["platform"]
        status = rec["measurement_status"]
        cpu_s = rec.get("cpu_seconds")
        exit_code = rec.get("exit_code")

        if cat == "github_actions_ci":
            if kind == "unmeasured_gap":
                gha_unmeasured_gaps.append(
                    {
                        "run_id": rec["run_id"],
                        "timestamp_utc": rec["timestamp_utc"],
                        "mission": rec["mission"],
                        "step": rec["step"],
                        "notes": rec.get("notes", ""),
                    }
                )
            elif kind in ("run", "cumulative_snapshot") and rec.get("superseded_by") is None:
                gha_confirmed_cpu_s += float(cpu_s)
                gha_run_count += 1
            continue

        # local_stage0
        pstats = _ensure_platform(plat)

        if kind == "unmeasured_gap":
            pstats["unmeasured_gaps"] += 1
            unmeasured_local_gaps.append(
                {
                    "run_id": rec["run_id"],
                    "platform": plat,
                    "timestamp_utc": rec["timestamp_utc"],
                    "mission": rec["mission"],
                    "step": rec["step"],
                    "source": rec["source"],
                    "notes": rec.get("notes", ""),
                }
            )
            continue

        if kind == "cumulative_snapshot" and rec.get("superseded_by") is not None:
            pstats["superseded_snapshots"] += 1
            superseded_snapshots.append(
                {
                    "run_id": rec["run_id"],
                    "platform": plat,
                    "cpu_seconds": float(cpu_s),
                    "superseded_by": rec["superseded_by"],
                }
            )
            continue

        val = float(cpu_s)
        local_confirmed_cpu_s += val
        pstats["confirmed_cpu_seconds"] += val

        if status == "measured":
            local_measured_only_cpu_s += val
        elif status == "mixed_measured_and_estimated":
            local_mixed_snapshot_cpu_s += val
        elif status == "estimated":
            local_estimated_only_cpu_s += val

        if kind == "run":
            local_active_run_count += 1
            pstats["active_runs"] += 1
            if exit_code is not None and exit_code != 0:
                local_failed_run_count += 1
                local_failed_run_cpu_s += val
                pstats["failed_runs"] += 1
                pstats["failed_runs_cpu_seconds"] += val
        elif kind == "cumulative_snapshot":
            local_active_snapshot_count += 1
            pstats["active_snapshots"] += 1

    for pstats in by_platform_local.values():
        pstats["confirmed_cpu_seconds"] = round(pstats["confirmed_cpu_seconds"], 6)
        pstats["confirmed_cpu_hours"] = round(pstats["confirmed_cpu_seconds"] / 3600.0, 6)
        pstats["failed_runs_cpu_seconds"] = round(pstats["failed_runs_cpu_seconds"], 6)

    remaining_upper_bound_s = cap_seconds - local_confirmed_cpu_s
    remaining_upper_bound_h = remaining_upper_bound_s / 3600.0
    remaining_is_certain = len(unmeasured_local_gaps) == 0

    return {
        "schema_version": SCHEMA_VERSION,
        "policy": policy,
        "local_stage0": {
            "stage0_cap_cpu_seconds": cap_seconds,
            "stage0_cap_cpu_hours": cap_hours,
            "confirmed_cpu_seconds": round(local_confirmed_cpu_s, 6),
            "confirmed_cpu_hours": round(local_confirmed_cpu_s / 3600.0, 6),
            "breakdown_by_status": {
                "measured_only_cpu_seconds": round(local_measured_only_cpu_s, 6),
                "mixed_measured_and_estimated_cpu_seconds": round(
                    local_mixed_snapshot_cpu_s, 6
                ),
                "estimated_only_cpu_seconds": round(local_estimated_only_cpu_s, 6),
            },
            "by_platform": by_platform_local,
            "active_runs": local_active_run_count,
            "active_snapshots": local_active_snapshot_count,
            "failed_runs": local_failed_run_count,
            "failed_runs_cpu_seconds": round(local_failed_run_cpu_s, 6),
            "superseded_snapshots": superseded_snapshots,
            "unmeasured_local_gaps": unmeasured_local_gaps,
            "remaining_budget_certain": remaining_is_certain,
            "remaining_budget_status": (
                "exact_confirmed" if remaining_is_certain else "uncertain_unmeasured_gaps"
            ),
            "remaining_cpu_seconds_upper_bound": round(remaining_upper_bound_s, 6),
            "remaining_cpu_hours_upper_bound": round(remaining_upper_bound_h, 6),
            "remaining_cpu_seconds_exact": (
                round(remaining_upper_bound_s, 6) if remaining_is_certain else None
            ),
            "remaining_cpu_hours_exact": (
                round(remaining_upper_bound_h, 6) if remaining_is_certain else None
            ),
        },
        "github_actions_ci": {
            "separate_from_local_stage0_budget": True,
            "confirmed_cpu_seconds": round(gha_confirmed_cpu_s, 6),
            "confirmed_cpu_hours": round(gha_confirmed_cpu_s / 3600.0, 6),
            "recorded_runs": gha_run_count,
            "unmeasured_gaps": gha_unmeasured_gaps,
        },
    }


def evaluate_preflight(
    ledger_path: pathlib.Path,
    mission: str = "M6",
    required_cpu_hours: Optional[float] = None,
) -> Tuple[int, Dict[str, Any]]:
    """Evaluate whether a mission (default: M6, 5.0 CPU-h) is authorized to start.

    Never approves when the ledger is invalid or when unresolved local_stage0
    unmeasured gaps make the remaining Stage 0 budget uncertain.
    """
    try:
        data = load_ledger(ledger_path)
    except LedgerValidationError as exc:
        return EXIT_INVALID_LEDGER, {
            "mission": mission,
            "approved": False,
            "verdict": "BLOCKED_INVALID_LEDGER",
            "reason": str(exc),
        }

    summary = summarize_ledger(data)
    local = summary["local_stage0"]
    policy = summary["policy"]

    req_h = (
        float(required_cpu_hours)
        if required_cpu_hours is not None
        else float(policy["m6_total_cap_cpu_hours"])
    )
    req_s = req_h * 3600.0

    result_base: Dict[str, Any] = {
        "mission": mission,
        "required_cpu_hours": req_h,
        "required_cpu_seconds": req_s,
        "confirmed_local_cpu_hours": local["confirmed_cpu_hours"],
        "confirmed_local_cpu_seconds": local["confirmed_cpu_seconds"],
        "remaining_cpu_hours_upper_bound": local["remaining_cpu_hours_upper_bound"],
        "remaining_budget_certain": local["remaining_budget_certain"],
        "unmeasured_local_gap_ids": [g["run_id"] for g in local["unmeasured_local_gaps"]],
    }

    if not local["remaining_budget_certain"]:
        gap_ids = result_base["unmeasured_local_gap_ids"]
        return EXIT_BLOCKED_UNCERTAIN, {
            **result_base,
            "approved": False,
            "verdict": "BLOCKED_UNCERTAIN_BUDGET",
            "reason": (
                f"Confirmed local spend ({local['confirmed_cpu_hours']:.4f} CPU-h) is below the "
                f"{local['stage0_cap_cpu_hours']:.1f} CPU-h cap, but {len(gap_ids)} unresolved "
                f"local_stage0 unmeasured/unconfirmed gap(s) exist ({', '.join(gap_ids)}). "
                "Remaining Stage 0 budget is uncertain; human reconciliation or transition approval "
                f"is required before starting {mission}."
            ),
        }

    exact_rem_s = float(local["remaining_cpu_seconds_exact"])
    if exact_rem_s < req_s:
        return EXIT_BLOCKED_INSUFFICIENT, {
            **result_base,
            "approved": False,
            "verdict": "BLOCKED_INSUFFICIENT_BUDGET",
            "reason": (
                f"Confirmed remaining Stage 0 budget ({exact_rem_s / 3600.0:.4f} CPU-h) is "
                f"less than required {req_h:.4f} CPU-h for {mission}."
            ),
        }

    return EXIT_APPROVED, {
        **result_base,
        "approved": True,
        "verdict": "APPROVED",
        "reason": (
            f"Ledger valid, zero unresolved local_stage0 unmeasured gaps, and confirmed "
            f"remaining Stage 0 budget ({exact_rem_s / 3600.0:.4f} CPU-h) >= required "
            f"{req_h:.4f} CPU-h for {mission}."
        ),
    }


def format_report_text(summary: Dict[str, Any]) -> str:
    local = summary["local_stage0"]
    gha = summary["github_actions_ci"]
    lines: List[str] = [
        "=== Stage 0 Compute Accounting Report ===",
        f"Stage 0 Shared Cap (local): {local['stage0_cap_cpu_hours']:.2f} CPU-h ({local['stage0_cap_cpu_seconds']:.1f} s)",
        "",
        "Local Stage 0 Consumption (confirmed, deduplicated, failed builds included):",
    ]
    for plat in sorted(local["by_platform"].keys()):
        p = local["by_platform"][plat]
        lines.append(
            f"  - {plat}: {p['confirmed_cpu_seconds']:.6f} s ({p['confirmed_cpu_hours']:.6f} CPU-h) "
            f"[snapshots={p['active_snapshots']}, runs={p['active_runs']}, "
            f"failed_runs={p['failed_runs']} ({p['failed_runs_cpu_seconds']:.2f} s), "
            f"superseded_snapshots={p['superseded_snapshots']}, unmeasured_gaps={p['unmeasured_gaps']}]"
        )
    lines.append(
        f"  - TOTAL CONFIRMED LOCAL: {local['confirmed_cpu_seconds']:.6f} s "
        f"({local['confirmed_cpu_hours']:.6f} CPU-h)"
    )
    b = local["breakdown_by_status"]
    lines.append(
        f"    (measured_only={b['measured_only_cpu_seconds']:.6f} s, "
        f"mixed_measured_and_estimated={b['mixed_measured_and_estimated_cpu_seconds']:.6f} s, "
        f"estimated_only={b['estimated_only_cpu_seconds']:.6f} s)"
    )
    if local["superseded_snapshots"]:
        sup_str = ", ".join(
            f"{s['run_id']} -> {s['superseded_by']}" for s in local["superseded_snapshots"]
        )
        lines.append(f"  - Superseded snapshots excluded from totals: {sup_str}")

    lines.append("")
    if local["remaining_budget_certain"]:
        lines.append(
            f"Remaining Stage 0 Budget (EXACT): {local['remaining_cpu_hours_exact']:.6f} CPU-h "
            f"({local['remaining_cpu_seconds_exact']:.6f} s)"
        )
    else:
        lines.append(
            f"Remaining Stage 0 Budget (UNCERTAIN — upper bound only): "
            f"<= {local['remaining_cpu_hours_upper_bound']:.6f} CPU-h "
            f"(<= {local['remaining_cpu_seconds_upper_bound']:.6f} s)"
        )
        lines.append(
            f"Unmeasured / Unconfirmed Local Gaps ({len(local['unmeasured_local_gaps'])}):"
        )
        for g in local["unmeasured_local_gaps"]:
            lines.append(
                f"  - [{g['platform']}] {g['run_id']} ({g['timestamp_utc']}): {g['notes']}"
            )

    lines.append("")
    lines.append("GitHub Actions CI (SEPARATE budget category, excluded from local Stage 0):")
    lines.append(
        f"  - Confirmed CI CPU: {gha['confirmed_cpu_seconds']:.6f} s "
        f"({gha['confirmed_cpu_hours']:.6f} CPU-h, runs={gha['recorded_runs']})"
    )
    lines.append(f"  - Unmeasured CI gaps: {len(gha['unmeasured_gaps'])}")
    for g in gha["unmeasured_gaps"]:
        lines.append(f"    * {g['run_id']} ({g['timestamp_utc']}): {g['notes']}")

    return "\n".join(lines) + "\n"


def format_report_markdown(summary: Dict[str, Any]) -> str:
    local = summary["local_stage0"]
    gha = summary["github_actions_ci"]
    lines: List[str] = [
        "## Stage 0 Compute Accounting Report",
        "",
        "| Category / Platform | Confirmed CPU (s) | Confirmed CPU (h) | Active Runs / Snapshots | Failed Runs (CPU s) | Unmeasured Gaps |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for plat in sorted(local["by_platform"].keys()):
        p = local["by_platform"][plat]
        lines.append(
            f"| Local (`{plat}`) | {p['confirmed_cpu_seconds']:.3f} | "
            f"{p['confirmed_cpu_hours']:.6f} | {p['active_runs']} / {p['active_snapshots']} | "
            f"{p['failed_runs']} ({p['failed_runs_cpu_seconds']:.2f}) | {p['unmeasured_gaps']} |"
        )
    lines.append(
        f"| **Total Confirmed Local Stage 0** | **{local['confirmed_cpu_seconds']:.3f}** | "
        f"**{local['confirmed_cpu_hours']:.6f}** | **{local['active_runs']} / {local['active_snapshots']}** | "
        f"**{local['failed_runs']} ({local['failed_runs_cpu_seconds']:.2f})** | **{len(local['unmeasured_local_gaps'])}** |"
    )
    lines.append(
        f"| GitHub Actions CI (separate) | {gha['confirmed_cpu_seconds']:.3f} | "
        f"{gha['confirmed_cpu_hours']:.6f} | {gha['recorded_runs']} / 0 | — | {len(gha['unmeasured_gaps'])} |"
    )
    lines.append("")
    if local["remaining_budget_certain"]:
        lines.append(
            f"- **Remaining Stage 0 Budget (Exact)**: `{local['remaining_cpu_hours_exact']:.6f} CPU-h` "
            f"(`{local['remaining_cpu_seconds_exact']:.3f} s` of `{local['stage0_cap_cpu_hours']:.1f} CPU-h`)"
        )
    else:
        lines.append(
            f"- **Remaining Stage 0 Budget (Uncertain — upper bound only)**: "
            f"`<= {local['remaining_cpu_hours_upper_bound']:.6f} CPU-h` "
            f"(`<= {local['remaining_cpu_seconds_upper_bound']:.3f} s` of `{local['stage0_cap_cpu_hours']:.1f} CPU-h`; "
            f"`{len(local['unmeasured_local_gaps'])}` unresolved local unmeasured/unconfirmed gap(s))"
        )
    return "\n".join(lines) + "\n"


def make_run_id(platform: str, step: str, timestamp_utc: Optional[str] = None) -> str:
    ts = (
        timestamp_utc
        if timestamp_utc is not None
        else datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    )
    ts_clean = re.sub(r"[^0-9TZ]", "", ts)[:16]
    step_clean = re.sub(r"[^a-zA-Z0-9_-]+", "-", step).strip("-").lower() or "step"
    return f"{normalize_platform(platform)}-{ts_clean}-{step_clean}-{uuid.uuid4().hex[:6]}"


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Stage 0 platform-independent CPU accounting ledger & preflight CLI."
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    p_val = sub.add_parser("validate", help="Validate ledger schema, deduplication, and hygiene.")
    p_val.add_argument(
        "--ledger",
        type=pathlib.Path,
        default=pathlib.Path("results/stage0_cpu_ledger.json"),
    )

    p_rep = sub.add_parser("report", help="Print Stage 0 CPU consumption & budget report.")
    p_rep.add_argument(
        "--ledger",
        type=pathlib.Path,
        default=pathlib.Path("results/stage0_cpu_ledger.json"),
    )
    p_rep.add_argument(
        "--format", choices=("text", "json", "markdown"), default="text"
    )

    p_pre = sub.add_parser(
        "preflight",
        help="Evaluate whether a mission (default M6, 5.0 CPU-h) is authorized to start.",
    )
    p_pre.add_argument(
        "--ledger",
        type=pathlib.Path,
        default=pathlib.Path("results/stage0_cpu_ledger.json"),
    )
    p_pre.add_argument("--mission", default="M6")
    p_pre.add_argument("--required-cpu-hours", type=float, default=None)
    p_pre.add_argument("--format", choices=("text", "json"), default="text")

    args = parser.parse_args(argv)

    if args.subcommand == "validate":
        try:
            data = load_ledger(args.ledger)
        except LedgerValidationError as exc:
            print(f"INVALID: {exc}", file=sys.stderr)
            return EXIT_INVALID_LEDGER
        print(
            f"VALID: {args.ledger} (schema_version={data['schema_version']}, "
            f"records={len(data['records'])})"
        )
        return 0

    if args.subcommand == "report":
        try:
            data = load_ledger(args.ledger)
            summary = summarize_ledger(data)
        except LedgerValidationError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return EXIT_INVALID_LEDGER
        if args.format == "json":
            print(json.dumps(summary, indent=2, ensure_ascii=False))
        elif args.format == "markdown":
            sys.stdout.write(format_report_markdown(summary))
        else:
            sys.stdout.write(format_report_text(summary))
        return 0

    if args.subcommand == "preflight":
        code, result = evaluate_preflight(
            args.ledger,
            mission=args.mission,
            required_cpu_hours=args.required_cpu_hours,
        )
        if args.format == "json":
            print(json.dumps(result, indent=2, ensure_ascii=False))
        else:
            print(f"Preflight [{result['mission']}]: {result['verdict']}")
            print(f"  Approved: {result['approved']}")
            print(f"  Reason:   {result['reason']}")
        return code

    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
