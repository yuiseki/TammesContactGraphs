#!/usr/bin/env python3
"""Platform-independent Stage 0 CPU accounting ledger, validator, reporter, and preflight CLI.

Architectural layers separated by this module:
  1. Resource measurement  -> handled by OS-specific wrappers (systemd cgroup v2 on Linux,
                              scripts/run_measured.py via RUSAGE_CHILDREN on Linux/macOS).
  2. Resource enforcement  -> environment-specific (Linux shared cgroup slice vs. macOS
                              advisory LEAN_NUM_THREADS / soft limits).
  3. Accounting (here)     -> portable, Git-tracked normalized JSON ledger
                              (results/stage0_cpu_ledger.json) separating measured values,
                              estimated/mixed values, human-approved accounting reserves
                              (reconciliations[]), and unresolved unmeasured gaps.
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
from typing import Any, Dict, List, Optional, Set, Tuple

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

    # Validate human-approved accounting reserves (reconciliations[])
    reconciliations = data.get("reconciliations", [])
    if not isinstance(reconciliations, list):
        errors.append("reconciliations must be a list.")
    else:
        seen_rec_ids: Set[str] = set()
        covered_gaps: Set[str] = set()
        for idx, item in enumerate(reconciliations):
            prefix = f"reconciliations[{idx}]"
            if not isinstance(item, dict):
                errors.append(f"{prefix}: reconciliation entry must be a JSON object.")
                continue
            rid = item.get("reconciliation_id")
            if not isinstance(rid, str) or not rid.strip():
                errors.append(f"{prefix}.reconciliation_id must be a non-empty string.")
            elif rid in seen_rec_ids:
                errors.append(f"{prefix}.reconciliation_id {rid!r} is duplicated.")
            else:
                seen_rec_ids.add(rid)

            for req_str in ("approved_by", "approval_ref", "approved_utc"):
                val = item.get(req_str)
                if not isinstance(val, str) or not val.strip():
                    errors.append(f"{prefix}.{req_str} must be a non-empty string.")

            res_cpu = item.get("reserved_cpu_seconds")
            if not _is_nonneg_number(res_cpu):
                errors.append(
                    f"{prefix}.reserved_cpu_seconds must be a non-negative number, got {res_cpu!r}"
                )

            gap_ids = item.get("covers_gap_ids")
            if not isinstance(gap_ids, list) or not gap_ids:
                errors.append(f"{prefix}.covers_gap_ids must be a non-empty list of gap run_ids.")
            else:
                for gid in gap_ids:
                    if not isinstance(gid, str) or not gid.strip():
                        errors.append(f"{prefix}.covers_gap_ids contains invalid id {gid!r}.")
                        continue
                    target = seen_ids.get(gid)
                    if target is None:
                        errors.append(f"{prefix}.covers_gap_ids references unknown run_id {gid!r}.")
                    elif target.get("record_kind") != "unmeasured_gap":
                        errors.append(
                            f"{prefix}.covers_gap_ids target {gid!r} is not an unmeasured_gap."
                        )
                    elif target.get("budget_category") != "local_stage0":
                        errors.append(
                            f"{prefix}.covers_gap_ids target {gid!r} must have budget_category='local_stage0'."
                        )
                    if gid in covered_gaps:
                        errors.append(
                            f"{prefix}.covers_gap_ids duplicates coverage of gap {gid!r}."
                        )
                    covered_gaps.add(gid)

            _check_no_local_paths(item, prefix, errors)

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
    """Compute platform-separated and budget-category-separated CPU accounting totals.

    Strictly distinguishes:
      - measured_only_cpu_seconds (pure directly measured runs)
      - mixed_measured_and_estimated_cpu_seconds & estimated_only_cpu_seconds
      - approved_reserves_cpu_seconds (human-approved accounting reserves in reconciliations[])
      - unresolved_unmeasured_local_gaps (unmeasured periods with no approved reserve)
    Never labels a remaining budget containing estimates or reserves as strictly measured.
    """
    errors = validate_ledger(data)
    if errors:
        raise LedgerValidationError(
            "Cannot summarize invalid ledger:\n  - " + "\n  - ".join(errors)
        )

    policy = data["policy"]
    cap_seconds = float(policy["stage0_shared_cap_cpu_seconds"])
    cap_hours = float(policy["stage0_shared_cap_cpu_hours"])

    reconciliations = data.get("reconciliations", [])
    reconciled_gap_map: Dict[str, str] = {}
    approved_reserves_cpu_s = 0.0
    approved_reserves_entries: List[Dict[str, Any]] = []
    for item in reconciliations:
        rid = item["reconciliation_id"]
        res_s = float(item["reserved_cpu_seconds"])
        approved_reserves_cpu_s += res_s
        for gid in item["covers_gap_ids"]:
            reconciled_gap_map[gid] = rid
        approved_reserves_entries.append(
            {
                "reconciliation_id": rid,
                "covers_gap_ids": list(item["covers_gap_ids"]),
                "reserved_cpu_seconds": round(res_s, 6),
                "reserved_cpu_hours": round(res_s / 3600.0, 6),
                "approved_by": item["approved_by"],
                "approval_ref": item["approval_ref"],
                "approved_utc": item["approved_utc"],
            }
        )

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
    unresolved_unmeasured_local_gaps: List[Dict[str, Any]] = []
    reconciled_unmeasured_local_gaps: List[Dict[str, Any]] = []

    gha_confirmed_cpu_s = 0.0
    gha_run_count = 0
    gha_unmeasured_gaps: List[Dict[str, Any]] = []

    def _ensure_platform(plat: str) -> Dict[str, Any]:
        if plat not in by_platform_local:
            by_platform_local[plat] = {
                "confirmed_cpu_seconds": 0.0,
                "confirmed_cpu_hours": 0.0,
                "measured_only_cpu_seconds": 0.0,
                "mixed_or_estimated_cpu_seconds": 0.0,
                "active_runs": 0,
                "active_snapshots": 0,
                "failed_runs": 0,
                "failed_runs_cpu_seconds": 0.0,
                "superseded_snapshots": 0,
                "unmeasured_gaps": 0,
                "unresolved_unmeasured_gaps": 0,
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
            gap_entry = {
                "run_id": rec["run_id"],
                "platform": plat,
                "timestamp_utc": rec["timestamp_utc"],
                "mission": rec["mission"],
                "step": rec["step"],
                "source": rec["source"],
                "notes": rec.get("notes", ""),
                "reconciled_by": reconciled_gap_map.get(rec["run_id"]),
            }
            unmeasured_local_gaps.append(gap_entry)
            if gap_entry["reconciled_by"] is None:
                pstats["unresolved_unmeasured_gaps"] += 1
                unresolved_unmeasured_local_gaps.append(gap_entry)
            else:
                reconciled_unmeasured_local_gaps.append(gap_entry)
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
            pstats["measured_only_cpu_seconds"] += val
        elif status == "mixed_measured_and_estimated":
            local_mixed_snapshot_cpu_s += val
            pstats["mixed_or_estimated_cpu_seconds"] += val
        elif status == "estimated":
            local_estimated_only_cpu_s += val
            pstats["mixed_or_estimated_cpu_seconds"] += val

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
        pstats["measured_only_cpu_seconds"] = round(pstats["measured_only_cpu_seconds"], 6)
        pstats["mixed_or_estimated_cpu_seconds"] = round(
            pstats["mixed_or_estimated_cpu_seconds"], 6
        )
        pstats["failed_runs_cpu_seconds"] = round(pstats["failed_runs_cpu_seconds"], 6)

    total_accounted_cpu_s = local_confirmed_cpu_s + approved_reserves_cpu_s
    remaining_bound_s = cap_seconds - total_accounted_cpu_s
    remaining_bound_h = remaining_bound_s / 3600.0

    has_unresolved_gaps = len(unresolved_unmeasured_local_gaps) > 0
    contains_estimates = (local_mixed_snapshot_cpu_s > 0.0) or (local_estimated_only_cpu_s > 0.0)
    contains_reserves = approved_reserves_cpu_s > 0.0 or len(approved_reserves_entries) > 0

    if has_unresolved_gaps:
        remaining_status = "uncertain_unmeasured_gaps"
        remaining_basis = "uncertain_upper_bound_only"
        strictly_measured = False
        effective_rem_s: Optional[float] = None
        effective_rem_h: Optional[float] = None
    elif contains_estimates or contains_reserves:
        remaining_status = "accounting_bound_includes_estimates_or_reserves"
        remaining_basis = "measured_plus_estimates_and_reserves"
        strictly_measured = False
        effective_rem_s = round(remaining_bound_s, 6)
        effective_rem_h = round(remaining_bound_h, 6)
    else:
        remaining_status = "strictly_measured"
        remaining_basis = "strictly_measured_only"
        strictly_measured = True
        effective_rem_s = round(remaining_bound_s, 6)
        effective_rem_h = round(remaining_bound_h, 6)

    return {
        "schema_version": SCHEMA_VERSION,
        "policy": policy,
        "local_stage0": {
            "stage0_cap_cpu_seconds": cap_seconds,
            "stage0_cap_cpu_hours": cap_hours,
            "confirmed_cpu_seconds": round(local_confirmed_cpu_s, 6),
            "confirmed_cpu_hours": round(local_confirmed_cpu_s / 3600.0, 6),
            "approved_reserves_cpu_seconds": round(approved_reserves_cpu_s, 6),
            "approved_reserves_cpu_hours": round(approved_reserves_cpu_s / 3600.0, 6),
            "approved_reserves": approved_reserves_entries,
            "total_accounted_cpu_seconds": round(total_accounted_cpu_s, 6),
            "total_accounted_cpu_hours": round(total_accounted_cpu_s / 3600.0, 6),
            "breakdown_by_status": {
                "measured_only_cpu_seconds": round(local_measured_only_cpu_s, 6),
                "mixed_measured_and_estimated_cpu_seconds": round(
                    local_mixed_snapshot_cpu_s, 6
                ),
                "estimated_only_cpu_seconds": round(local_estimated_only_cpu_s, 6),
                "approved_reserves_cpu_seconds": round(approved_reserves_cpu_s, 6),
            },
            "contains_estimated_components": contains_estimates,
            "contains_approved_reserves": contains_reserves,
            "by_platform": by_platform_local,
            "active_runs": local_active_run_count,
            "active_snapshots": local_active_snapshot_count,
            "failed_runs": local_failed_run_count,
            "failed_runs_cpu_seconds": round(local_failed_run_cpu_s, 6),
            "superseded_snapshots": superseded_snapshots,
            "unmeasured_local_gaps": unmeasured_local_gaps,
            "unresolved_unmeasured_local_gaps": unresolved_unmeasured_local_gaps,
            "reconciled_unmeasured_local_gaps": reconciled_unmeasured_local_gaps,
            "remaining_budget_certain": not has_unresolved_gaps,
            "remaining_budget_strictly_measured": strictly_measured,
            "remaining_budget_status": remaining_status,
            "remaining_budget_basis": remaining_basis,
            "remaining_cpu_seconds_upper_bound": round(remaining_bound_s, 6),
            "remaining_cpu_hours_upper_bound": round(remaining_bound_h, 6),
            "remaining_cpu_seconds_effective": effective_rem_s,
            "remaining_cpu_hours_effective": effective_rem_h,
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

    unresolved_gap_ids = [g["run_id"] for g in local["unresolved_unmeasured_local_gaps"]]
    result_base: Dict[str, Any] = {
        "mission": mission,
        "required_cpu_hours": req_h,
        "required_cpu_seconds": req_s,
        "confirmed_local_cpu_hours": local["confirmed_cpu_hours"],
        "confirmed_local_cpu_seconds": local["confirmed_cpu_seconds"],
        "approved_reserves_cpu_hours": local["approved_reserves_cpu_hours"],
        "approved_reserves_cpu_seconds": local["approved_reserves_cpu_seconds"],
        "total_accounted_cpu_hours": local["total_accounted_cpu_hours"],
        "remaining_cpu_hours_upper_bound": local["remaining_cpu_hours_upper_bound"],
        "remaining_budget_certain": local["remaining_budget_certain"],
        "remaining_budget_strictly_measured": local["remaining_budget_strictly_measured"],
        "remaining_budget_basis": local["remaining_budget_basis"],
        "unresolved_local_gap_ids": unresolved_gap_ids,
    }

    if unresolved_gap_ids:
        return EXIT_BLOCKED_UNCERTAIN, {
            **result_base,
            "approved": False,
            "verdict": "BLOCKED_UNCERTAIN_BUDGET",
            "reason": (
                f"Confirmed local spend ({local['confirmed_cpu_hours']:.4f} CPU-h) is below the "
                f"{local['stage0_cap_cpu_hours']:.1f} CPU-h cap, but {len(unresolved_gap_ids)} unresolved "
                f"local_stage0 unmeasured/unconfirmed gap(s) exist ({', '.join(unresolved_gap_ids)}). "
                "Remaining Stage 0 budget is uncertain; human reconciliation or an approved accounting "
                f"reserve is required before starting {mission}."
            ),
        }

    eff_rem_s = float(local["remaining_cpu_seconds_effective"])
    if eff_rem_s < req_s:
        return EXIT_BLOCKED_INSUFFICIENT, {
            **result_base,
            "approved": False,
            "verdict": "BLOCKED_INSUFFICIENT_BUDGET",
            "reason": (
                f"Effective remaining Stage 0 budget ({eff_rem_s / 3600.0:.4f} CPU-h; "
                f"basis={local['remaining_budget_basis']}) is less than required "
                f"{req_h:.4f} CPU-h for {mission}."
            ),
        }

    basis_note = (
        "strictly measured"
        if local["remaining_budget_strictly_measured"]
        else "accounting bound including estimated/mixed baseline and/or human-approved reserves (not strictly measured)"
    )
    return EXIT_APPROVED, {
        **result_base,
        "approved": True,
        "verdict": "APPROVED",
        "reason": (
            f"Ledger valid, zero unresolved local_stage0 unmeasured gaps, and remaining "
            f"Stage 0 budget ({eff_rem_s / 3600.0:.4f} CPU-h; {basis_note}) >= required "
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
        "Local Stage 0 Consumption (deduplicated, failed builds included):",
    ]
    for plat in sorted(local["by_platform"].keys()):
        p = local["by_platform"][plat]
        lines.append(
            f"  - {plat}: {p['confirmed_cpu_seconds']:.6f} s ({p['confirmed_cpu_hours']:.6f} CPU-h) "
            f"[measured_only={p['measured_only_cpu_seconds']:.6f} s, "
            f"mixed_or_estimated={p['mixed_or_estimated_cpu_seconds']:.6f} s, "
            f"snapshots={p['active_snapshots']}, runs={p['active_runs']}, "
            f"failed_runs={p['failed_runs']} ({p['failed_runs_cpu_seconds']:.2f} s), "
            f"superseded_snapshots={p['superseded_snapshots']}, "
            f"unresolved_gaps={p['unresolved_unmeasured_gaps']}/{p['unmeasured_gaps']}]"
        )
    b = local["breakdown_by_status"]
    lines.append(
        f"  - Confirmed Local Subtotal: {local['confirmed_cpu_seconds']:.6f} s "
        f"({local['confirmed_cpu_hours']:.6f} CPU-h)"
    )
    lines.append(
        f"      * Measured only:               {b['measured_only_cpu_seconds']:.6f} s"
    )
    lines.append(
        f"      * Mixed measured & estimated:  {b['mixed_measured_and_estimated_cpu_seconds']:.6f} s"
    )
    lines.append(
        f"      * Estimated only:              {b['estimated_only_cpu_seconds']:.6f} s"
    )
    lines.append(
        f"  - Approved Accounting Reserves:    {local['approved_reserves_cpu_seconds']:.6f} s "
        f"({local['approved_reserves_cpu_hours']:.6f} CPU-h, entries={len(local['approved_reserves'])})"
    )
    lines.append(
        f"  - TOTAL ACCOUNTED LOCAL:           {local['total_accounted_cpu_seconds']:.6f} s "
        f"({local['total_accounted_cpu_hours']:.6f} CPU-h)"
    )
    if local["superseded_snapshots"]:
        sup_str = ", ".join(
            f"{s['run_id']} -> {s['superseded_by']}" for s in local["superseded_snapshots"]
        )
        lines.append(f"  - Superseded snapshots excluded from totals: {sup_str}")

    lines.append("")
    status = local["remaining_budget_status"]
    if status == "strictly_measured":
        lines.append(
            f"Remaining Stage 0 Budget (STRICTLY MEASURED): "
            f"{local['remaining_cpu_hours_effective']:.6f} CPU-h "
            f"({local['remaining_cpu_seconds_effective']:.6f} s)"
        )
    elif status == "accounting_bound_includes_estimates_or_reserves":
        lines.append(
            f"Remaining Stage 0 Budget (ACCOUNTING BOUND — includes estimated/mixed baseline "
            f"and/or approved reserves; NOT strictly measured): "
            f"{local['remaining_cpu_hours_effective']:.6f} CPU-h "
            f"({local['remaining_cpu_seconds_effective']:.6f} s)"
        )
    else:
        lines.append(
            f"Remaining Stage 0 Budget (UNCERTAIN — upper bound only; unresolved unmeasured gaps): "
            f"<= {local['remaining_cpu_hours_upper_bound']:.6f} CPU-h "
            f"(<= {local['remaining_cpu_seconds_upper_bound']:.6f} s)"
        )

    if local["unresolved_unmeasured_local_gaps"]:
        lines.append(
            f"Unresolved Unmeasured / Unconfirmed Local Gaps ({len(local['unresolved_unmeasured_local_gaps'])}):"
        )
        for g in local["unresolved_unmeasured_local_gaps"]:
            lines.append(
                f"  - [{g['platform']}] {g['run_id']} ({g['timestamp_utc']}): {g['notes']}"
            )
    if local["reconciled_unmeasured_local_gaps"]:
        lines.append(
            f"Reconciled Local Gaps Covered by Approved Reserves ({len(local['reconciled_unmeasured_local_gaps'])}):"
        )
        for g in local["reconciled_unmeasured_local_gaps"]:
            lines.append(
                f"  - [{g['platform']}] {g['run_id']} -> {g['reconciled_by']}"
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
        "| Category / Platform | Measured Only (s) | Mixed / Estimated (s) | Approved Reserves (s) | Total Accounted (h) | Failed Runs (CPU s) | Unresolved Gaps |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for plat in sorted(local["by_platform"].keys()):
        p = local["by_platform"][plat]
        lines.append(
            f"| Local (`{plat}`) | {p['measured_only_cpu_seconds']:.3f} | "
            f"{p['mixed_or_estimated_cpu_seconds']:.3f} | 0.000 | "
            f"{p['confirmed_cpu_hours']:.6f} | "
            f"{p['failed_runs']} ({p['failed_runs_cpu_seconds']:.2f}) | "
            f"{p['unresolved_unmeasured_gaps']} |"
        )
    if local["approved_reserves_cpu_seconds"] > 0.0 or local["approved_reserves"]:
        lines.append(
            f"| Human-Approved Reserves | 0.000 | 0.000 | "
            f"{local['approved_reserves_cpu_seconds']:.3f} | "
            f"{local['approved_reserves_cpu_hours']:.6f} | — | — |"
        )
    b = local["breakdown_by_status"]
    mixed_est = (
        b["mixed_measured_and_estimated_cpu_seconds"] + b["estimated_only_cpu_seconds"]
    )
    lines.append(
        f"| **Total Accounted Local Stage 0** | **{b['measured_only_cpu_seconds']:.3f}** | "
        f"**{mixed_est:.3f}** | **{local['approved_reserves_cpu_seconds']:.3f}** | "
        f"**{local['total_accounted_cpu_hours']:.6f}** | "
        f"**{local['failed_runs']} ({local['failed_runs_cpu_seconds']:.2f})** | "
        f"**{len(local['unresolved_unmeasured_local_gaps'])}** |"
    )
    lines.append(
        f"| GitHub Actions CI (separate) | {gha['confirmed_cpu_seconds']:.3f} | 0.000 | 0.000 | "
        f"{gha['confirmed_cpu_hours']:.6f} | — | {len(gha['unmeasured_gaps'])} |"
    )
    lines.append("")
    status = local["remaining_budget_status"]
    if status == "strictly_measured":
        lines.append(
            f"- **Remaining Stage 0 Budget (Strictly Measured)**: "
            f"`{local['remaining_cpu_hours_effective']:.6f} CPU-h` "
            f"(`{local['remaining_cpu_seconds_effective']:.3f} s` of `{local['stage0_cap_cpu_hours']:.1f} CPU-h`)"
        )
    elif status == "accounting_bound_includes_estimates_or_reserves":
        lines.append(
            f"- **Remaining Stage 0 Budget (Accounting Bound — includes estimates/reserves, not strictly measured)**: "
            f"`{local['remaining_cpu_hours_effective']:.6f} CPU-h` "
            f"(`{local['remaining_cpu_seconds_effective']:.3f} s` of `{local['stage0_cap_cpu_hours']:.1f} CPU-h`)"
        )
    else:
        lines.append(
            f"- **Remaining Stage 0 Budget (Uncertain — upper bound only)**: "
            f"`<= {local['remaining_cpu_hours_upper_bound']:.6f} CPU-h` "
            f"(`<= {local['remaining_cpu_seconds_upper_bound']:.3f} s` of `{local['stage0_cap_cpu_hours']:.1f} CPU-h`; "
            f"`{len(local['unresolved_unmeasured_local_gaps'])}` unresolved local unmeasured/unconfirmed gap(s))"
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
            f"records={len(data['records'])}, reconciliations={len(data.get('reconciliations', []))})"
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
