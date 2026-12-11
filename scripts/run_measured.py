#!/usr/bin/env python3
"""Run a command while measuring wall time, CPU time, and max RSS (Linux & macOS),
streaming output live and saving logs, JSONL metrics, and optional normalized Stage 0
ledger records without swallowing exit codes.

Child processes are launched in their own POSIX session/process group so that
interruptions (KeyboardInterrupt / SIGTERM) terminate the entire descendant tree
rather than leaving orphaned worker processes behind."""

from __future__ import annotations

import argparse
import datetime
import json
import os
import pathlib
import resource
import signal
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional

# Allow importing sibling scripts/stage0_ledger.py regardless of current working directory.
_SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import stage0_ledger  # noqa: E402


def max_rss_to_bytes(ru_maxrss: int) -> int:
    # On macOS (darwin), ru_maxrss is in bytes; on Linux it is in KiB.
    if sys.platform == "darwin":
        return int(ru_maxrss)
    return int(ru_maxrss) * 1024


def append_metric(metrics_file: pathlib.Path, record: Dict[str, Any]) -> None:
    metrics_file.parent.mkdir(parents=True, exist_ok=True)
    with metrics_file.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record, sort_keys=True) + "\n")


def _detect_git_ref() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        return out or "unknown"
    except Exception:
        return "unknown"


def _terminate_process_group(proc: subprocess.Popen[str], grace_seconds: float = 3.0) -> None:
    """Terminate proc and all descendants in its process group (POSIX)."""
    pgid = proc.pid
    # 1. Graceful SIGTERM to the entire process group
    if hasattr(os, "killpg"):
        try:
            os.killpg(pgid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    elif proc.poll() is None:
        proc.terminate()

    # 2. Wait for the group leader to exit, then escalate to SIGKILL if needed
    try:
        proc.wait(timeout=grace_seconds)
    except subprocess.TimeoutExpired:
        if hasattr(os, "killpg"):
            try:
                os.killpg(pgid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        else:
            proc.kill()
        proc.wait()

    # 3. Ensure no surviving descendants remain in the process group even if leader exited
    if hasattr(os, "killpg"):
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass


def run_measured(
    step_name: str,
    cmd: List[str],
    log_file: Optional[pathlib.Path],
    metrics_file: Optional[pathlib.Path],
    ledger_file: Optional[pathlib.Path] = None,
    run_id: Optional[str] = None,
    mission: str = "unspecified",
    budget_category: str = "local_stage0",
    git_ref: Optional[str] = None,
    notes: Optional[str] = None,
) -> int:
    if not cmd:
        print("ERROR: No command specified after '--'.", file=sys.stderr)
        return 2

    if log_file is not None:
        log_file.parent.mkdir(parents=True, exist_ok=True)

    r_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t_start = time.monotonic()
    started_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    log_fh = log_file.open("w", encoding="utf-8") if log_file is not None else None
    proc: Optional[subprocess.Popen[str]] = None
    rc: int = 1
    interrupted_sig: Optional[int] = None

    def _handle_sigterm(signum: int, _frame: Any) -> None:
        nonlocal interrupted_sig
        interrupted_sig = signum
        raise KeyboardInterrupt(f"Received signal {signum}")

    prev_sigterm = signal.getsignal(signal.SIGTERM)
    try:
        signal.signal(signal.SIGTERM, _handle_sigterm)
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
            start_new_session=True,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            if log_fh is not None:
                log_fh.write(line)
                log_fh.flush()
        rc = proc.wait()
    except KeyboardInterrupt:
        if proc is not None:
            _terminate_process_group(proc)
        rc = 128 + interrupted_sig if interrupted_sig is not None else 130
    except OSError as exc:
        print(f"ERROR: failed to execute command {cmd[0]!r}: {exc}", file=sys.stderr)
        rc = 127
    finally:
        signal.signal(signal.SIGTERM, prev_sigterm)
        if proc is not None and proc.stdout is not None:
            try:
                proc.stdout.close()
            except OSError:
                pass
        if log_fh is not None:
            log_fh.close()

        wall = time.monotonic() - t_start
        r_after = resource.getrusage(resource.RUSAGE_CHILDREN)

        user_s = max(0.0, r_after.ru_utime - r_before.ru_utime)
        sys_s = max(0.0, r_after.ru_stime - r_before.ru_stime)
        cpu_s = user_s + sys_s
        rss_bytes = max_rss_to_bytes(r_after.ru_maxrss)
        rss_mib = rss_bytes / (1024.0 * 1024.0)

        record: Dict[str, Any] = {
            "step": step_name,
            "command": cmd,
            "exit_code": rc,
            "started_utc": started_utc,
            "wall_seconds": round(wall, 3),
            "user_seconds": round(user_s, 3),
            "sys_seconds": round(sys_s, 3),
            "cpu_seconds": round(cpu_s, 3),
            "max_rss_bytes": rss_bytes,
            "max_rss_mib": round(rss_mib, 1),
            "platform": sys.platform,
        }
        if metrics_file is not None:
            append_metric(metrics_file, record)

        if ledger_file is not None:
            norm_platform = stage0_ledger.normalize_platform(sys.platform)
            resolved_run_id = run_id or stage0_ledger.make_run_id(
                norm_platform, step_name, started_utc
            )
            resolved_ref = git_ref if git_ref is not None else _detect_git_ref()
            ledger_rec: Dict[str, Any] = {
                "run_id": resolved_run_id,
                "record_kind": "run",
                "budget_category": budget_category,
                "platform": norm_platform,
                "measurement_method": "python_rusage_children",
                "measurement_status": "measured",
                "timestamp_utc": started_utc,
                "mission": mission,
                "step": step_name,
                "command": stage0_ledger.sanitize_command(cmd),
                "exit_code": rc,
                "wall_seconds": round(wall, 3),
                "cpu_seconds": round(cpu_s, 6),
                "user_seconds": round(user_s, 6),
                "sys_seconds": round(sys_s, 6),
                "max_rss_bytes": rss_bytes,
                "git_ref": resolved_ref,
                "superseded_by": None,
                "source": "scripts/run_measured.py",
                "notes": notes or "",
            }
            stage0_ledger.append_record(ledger_file, ledger_rec)

        print(
            f"[metrics] step={step_name} exit={rc} wall={wall:.2f}s "
            f"cpu={cpu_s:.2f}s (user={user_s:.2f}s sys={sys_s:.2f}s) "
            f"max_rss={rss_mib:.1f} MiB ({rss_bytes} B)"
        )

    return rc


def render_summary(
    metrics_file: pathlib.Path,
    manifest_file: pathlib.Path,
    toolchain_file: pathlib.Path,
    git_sha: str,
    lean_version: str,
    output_file: Optional[pathlib.Path],
) -> int:
    records: List[Dict[str, Any]] = []
    if metrics_file.is_file():
        for raw_line in metrics_file.read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if line:
                records.append(json.loads(line))

    toolchain = toolchain_file.read_text(encoding="utf-8").strip() if toolchain_file.is_file() else "unknown"
    deps: List[str] = []
    if manifest_file.is_file():
        manifest = json.loads(manifest_file.read_text(encoding="utf-8"))
        for pkg in manifest.get("packages", []):
            if not pkg.get("inherited", False):
                deps.append(f"`{pkg.get('name')}` @ `{pkg.get('rev')}`")

    lines: List[str] = [
        "## Lean Verification Summary",
        "",
        f"- **Git SHA**: `{git_sha}`",
        f"- **Toolchain (`lean-toolchain`)**: `{toolchain}`",
        f"- **Lean Version**: `{lean_version}`",
        f"- **Direct Dependencies (`lake-manifest.json`)**: {', '.join(deps) if deps else 'none'}",
        "",
        "| Step | Exit | Wall (s) | CPU (s) | User (s) | Sys (s) | Max RSS (MiB) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]

    total_wall = 0.0
    total_cpu = 0.0
    max_rss_mib = 0.0
    has_cpu = False
    has_rss = False
    unmeasured_cpu_steps: List[str] = []
    unmeasured_rss_steps: List[str] = []

    for r in records:
        step = str(r.get("step", "unknown"))
        wall = r.get("wall_seconds")
        cpu = r.get("cpu_seconds")
        user_s = r.get("user_seconds")
        sys_s = r.get("sys_seconds")
        rss = r.get("max_rss_mib")

        if isinstance(wall, (int, float)):
            total_wall += float(wall)
        if isinstance(cpu, (int, float)):
            total_cpu += float(cpu)
            has_cpu = True
        else:
            unmeasured_cpu_steps.append(step)
        if isinstance(rss, (int, float)):
            max_rss_mib = max(max_rss_mib, float(rss))
            has_rss = True
        else:
            unmeasured_rss_steps.append(step)

        fmt_wall = f"{wall:.2f}" if isinstance(wall, (int, float)) else "N/A"
        fmt_cpu = f"{cpu:.2f}" if isinstance(cpu, (int, float)) else "N/A (unmeasured)"
        fmt_user = f"{user_s:.2f}" if isinstance(user_s, (int, float)) else "N/A"
        fmt_sys = f"{sys_s:.2f}" if isinstance(sys_s, (int, float)) else "N/A"
        fmt_rss = f"{rss:.1f}" if isinstance(rss, (int, float)) else "N/A (unmeasured)"
        lines.append(
            f"| `{step}` | `{r.get('exit_code', '?')}` | "
            f"{fmt_wall} | {fmt_cpu} | {fmt_user} | {fmt_sys} | {fmt_rss} |"
        )

    if has_cpu:
        total_cpu_str = (
            f"**{total_cpu:.2f} (measured steps only)**"
            if unmeasured_cpu_steps
            else f"**{total_cpu:.2f}**"
        )
    else:
        total_cpu_str = "**N/A (unmeasured)**"

    if has_rss:
        peak_rss_str = (
            f"**{max_rss_mib:.1f} (measured steps only)**"
            if unmeasured_rss_steps
            else f"**{max_rss_mib:.1f}**"
        )
    else:
        peak_rss_str = "**N/A (unmeasured)**"

    lines.append(
        f"| **Total / Peak** | — | **{total_wall:.2f}** | "
        f"{total_cpu_str} | — | — | {peak_rss_str} |"
    )
    lines.append("")
    if unmeasured_cpu_steps or unmeasured_rss_steps:
        unmeasured_list = ", ".join(
            f"`{s}`" for s in sorted(set(unmeasured_cpu_steps + unmeasured_rss_steps))
        )
        lines.append(
            f"_Note: CPU time and max RSS for {unmeasured_list} are unmeasured (`N/A`) "
            f"and are excluded from—not treated as `0.00` in—the total/peak row._"
        )
    lines.append(
        "_Note: GitHub Actions resource usage is tracked in a separate CI category, "
        "excluded from the local Stage 0 CPU ledger (`results/stage0_cpu_ledger.json`)._"
    )

    markdown = "\n".join(lines) + "\n"
    if output_file is not None:
        output_file.parent.mkdir(parents=True, exist_ok=True)
        output_file.write_text(markdown, encoding="utf-8")
    sys.stdout.write(markdown)
    return 0


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Run a command with resource measurements, optional ledger recording, or CI summary rendering."
    )
    parser.add_argument("--step", default="command", help="Logical step name for metrics.")
    parser.add_argument("--log-file", type=pathlib.Path, default=None, help="Path to write combined output log.")
    parser.add_argument("--metrics-file", type=pathlib.Path, default=None, help="Path to append JSONL metrics.")
    parser.add_argument(
        "--ledger",
        type=pathlib.Path,
        default=None,
        help="Optional path to normalized Stage 0 JSON ledger (e.g. results/stage0_cpu_ledger.json) to append this run.",
    )
    parser.add_argument("--run-id", default=None, help="Optional explicit run_id when writing to --ledger.")
    parser.add_argument("--mission", default="unspecified", help="Mission tag when writing to --ledger.")
    parser.add_argument(
        "--budget-category",
        choices=stage0_ledger.VALID_BUDGET_CATEGORIES,
        default="local_stage0",
        help="Budget category when writing to --ledger.",
    )
    parser.add_argument("--git-ref", default=None, help="Optional git commit/ref when writing to --ledger.")
    parser.add_argument("--notes", default="", help="Optional short note when writing to --ledger.")
    parser.add_argument(
        "--record-wall",
        type=float,
        default=None,
        help="Record a wall-time-only metric (e.g. for an external GitHub Action step) without running a command.",
    )
    parser.add_argument("--exit-code", type=int, default=0, help="Exit code to record with --record-wall.")
    parser.add_argument("--render-summary", action="store_true", help="Render Markdown summary from --metrics-file.")
    parser.add_argument("--manifest-file", type=pathlib.Path, default=pathlib.Path("lake-manifest.json"))
    parser.add_argument("--toolchain-file", type=pathlib.Path, default=pathlib.Path("lean-toolchain"))
    parser.add_argument("--git-sha", default="unknown")
    parser.add_argument("--lean-version", default="unknown")
    parser.add_argument("--summary-out", type=pathlib.Path, default=None)
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to run (preceded by '--').")
    args = parser.parse_args(argv)

    if args.render_summary:
        if args.metrics_file is None:
            print("ERROR: --metrics-file is required with --render-summary.", file=sys.stderr)
            return 2
        return render_summary(
            metrics_file=args.metrics_file,
            manifest_file=args.manifest_file,
            toolchain_file=args.toolchain_file,
            git_sha=args.git_sha,
            lean_version=args.lean_version,
            output_file=args.summary_out,
        )

    if args.record_wall is not None:
        if args.metrics_file is None:
            print("ERROR: --metrics-file is required with --record-wall.", file=sys.stderr)
            return 2
        append_metric(
            args.metrics_file,
            {
                "step": args.step,
                "exit_code": args.exit_code,
                "started_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "wall_seconds": round(args.record_wall, 3),
                "cpu_seconds": None,
                "user_seconds": None,
                "sys_seconds": None,
                "max_rss_bytes": None,
                "max_rss_mib": None,
                "platform": sys.platform,
            },
        )
        return 0

    cmd = list(args.cmd)
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    return run_measured(
        step_name=args.step,
        cmd=cmd,
        log_file=args.log_file,
        metrics_file=args.metrics_file,
        ledger_file=args.ledger,
        run_id=args.run_id,
        mission=args.mission,
        budget_category=args.budget_category,
        git_ref=args.git_ref,
        notes=args.notes,
    )


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
