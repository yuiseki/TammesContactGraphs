#!/usr/bin/env python3
"""Run a command while measuring wall time, CPU time, and max RSS (Linux & macOS),
streaming output live and saving logs + JSONL metrics without swallowing exit codes."""

from __future__ import annotations

import argparse
import datetime
import json
import pathlib
import resource
import subprocess
import sys
import time
from typing import Any, Dict, List


def max_rss_to_bytes(ru_maxrss: int) -> int:
    # On macOS (darwin), ru_maxrss is in bytes; on Linux it is in KiB.
    if sys.platform == "darwin":
        return int(ru_maxrss)
    return int(ru_maxrss) * 1024


def append_metric(metrics_file: pathlib.Path, record: Dict[str, Any]) -> None:
    metrics_file.parent.mkdir(parents=True, exist_ok=True)
    with metrics_file.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record, sort_keys=True) + "\n")


def run_measured(
    step_name: str,
    cmd: List[str],
    log_file: pathlib.Path | None,
    metrics_file: pathlib.Path | None,
) -> int:
    if not cmd:
        print("ERROR: No command specified after '--'.", file=sys.stderr)
        return 2

    if log_file is not None:
        log_file.parent.mkdir(parents=True, exist_ok=True)

    r_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t_start = time.monotonic()
    started_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()

    log_fh = log_file.open("w", encoding="utf-8") if log_file is not None else None
    try:
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            if log_fh is not None:
                log_fh.write(line)
                log_fh.flush()
        rc = proc.wait()
    finally:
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
    output_file: pathlib.Path | None,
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
        "_Note: GitHub Actions resource usage is tracked separately from the local Linux Stage 0 CPU ledger._"
    )

    markdown = "\n".join(lines) + "\n"
    if output_file is not None:
        output_file.parent.mkdir(parents=True, exist_ok=True)
        output_file.write_text(markdown, encoding="utf-8")
    sys.stdout.write(markdown)
    return 0


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(description="Run a command with resource measurements or render CI summary.")
    parser.add_argument("--step", default="command", help="Logical step name for metrics.")
    parser.add_argument("--log-file", type=pathlib.Path, default=None, help="Path to write combined output log.")
    parser.add_argument("--metrics-file", type=pathlib.Path, default=None, help="Path to append JSONL metrics.")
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
                "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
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
    return run_measured(args.step, cmd, args.log_file, args.metrics_file)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
