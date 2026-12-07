#!/usr/bin/env bash
# Enforce immutable shared cgroup v2 limits (MemoryMax=8G, MemorySwapMax=0, CPUQuota=400%)
# across all research workers and child processes under app-tammes17research.slice,
# monitor cumulative Stage 0 CPU consumption (hard ceiling <= 10 CPU-hours),
# stop execution before budget overflow, and record telemetry without `du`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
readonly SLICE="app-tammes17research.slice"
readonly HARD_CAP_CPU_SECONDS=36000

if [[ -n "${TAMMES17_RESEARCH_SLICE:-}" && "${TAMMES17_RESEARCH_SLICE}" != "$SLICE" ]]; then
  echo "ERROR: TAMMES17_RESEARCH_SLICE cannot override locked slice '$SLICE' (got '${TAMMES17_RESEARCH_SLICE}')" >&2
  exit 2
fi

TELEMETRY_OUT=""
DISK_PATHS="outputs/raw:build:results"
LEDGER_PATH="$ROOT/outputs/raw/stage0_cpu_ledger.json"
BUDGET_SECONDS="35400" # 9.833 CPU-hours safety ceiling (< 10.0 CPU-hours = 36000 s)

usage() {
  cat >&2 <<'EOF'
Usage: run_in_shared_cgroup.sh [--telemetry-out PATH] [--disk-paths P1:P2] [--ledger PATH] [--budget-seconds S] -- CMD [ARGS...]
Note: The shared slice is permanently locked to app-tammes17research.slice (--slice is rejected).
EOF
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --telemetry-out)
      [[ $# -ge 2 ]] || usage
      TELEMETRY_OUT="$2"
      shift 2
      ;;
    --disk-paths)
      [[ $# -ge 2 ]] || usage
      DISK_PATHS="$2"
      shift 2
      ;;
    --ledger)
      [[ $# -ge 2 ]] || usage
      LEDGER_PATH="$2"
      shift 2
      ;;
    --budget-seconds)
      [[ $# -ge 2 ]] || usage
      BUDGET_SECONDS="$2"
      shift 2
      ;;
    --slice|--slice=*)
      echo "ERROR: --slice is disabled to prevent cgroup limit bypass (locked to $SLICE)" >&2
      exit 2
      ;;
    --)
      shift
      break
      ;;
    -h|--help)
      usage
      ;;
    *)
      break
      ;;
  esac
done

[[ $# -ge 1 ]] || usage

if ! python3 -c "import sys; v=float(sys.argv[1]); sys.exit(0 if 0.0 < v <= $HARD_CAP_CPU_SECONDS else 1)" "$BUDGET_SECONDS"; then
  echo "ERROR: --budget-seconds must be in (0, $HARD_CAP_CPU_SECONDS], got '$BUDGET_SECONDS'" >&2
  exit 2
fi

if ! command -v systemd-run >/dev/null 2>&1 || ! command -v systemctl >/dev/null 2>&1; then
  echo "ERROR: systemd-run and systemctl are required to enforce shared cgroup limits" >&2
  exit 1
fi

# Lock resource limits directly on the shared parent slice so all concurrent
# workers and descendants share 8 GiB RAM, 0 swap, and 400% CPU quota.
systemctl --user set-property --runtime "$SLICE" \
  MemoryMax=8G MemorySwapMax=0 CPUQuota=400% MemoryAccounting=yes CPUAccounting=yes

if [[ -n "$TELEMETRY_OUT" ]]; then
  mkdir -p "$(dirname "$TELEMETRY_OUT")"
fi
mkdir -p "$(dirname "$LEDGER_PATH")"

exec systemd-run --user --scope -q \
  --slice="$SLICE" \
  -p MemoryMax=8G \
  -p MemorySwapMax=0 \
  -p CPUQuota=400% \
  -p MemoryAccounting=yes \
  -p CPUAccounting=yes \
  -- env \
    TAMMES17_IN_SHARED_CGROUP=1 \
    TAMMES17_RESEARCH_SLICE="$SLICE" \
    TAMMES17_TELEMETRY_OUT="$TELEMETRY_OUT" \
    TAMMES17_DISK_PATHS="$DISK_PATHS" \
    TAMMES17_LEDGER_PATH="$LEDGER_PATH" \
    TAMMES17_BUDGET_SECONDS="$BUDGET_SECONDS" \
    TAMMES17_REPO_ROOT="$ROOT" \
    PYTHONPYCACHEPREFIX="${PYTHONPYCACHEPREFIX:-/tmp/pycache}" \
    python3 -c '
import fcntl
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

EXPECTED_SLICE = "app-tammes17research.slice"
EXPECTED_MEM_MAX = 8 * 1024 * 1024 * 1024
EXPECTED_SWAP_MAX = "0"
EXPECTED_CPU_MAX = "400000 100000"
BASELINE_PRIOR_CPU_SECONDS = 907.12  # ~900s initial M1 Stage 0 + 7.12s hardening regression


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8").strip()


def parse_kv(text: str) -> dict[str, int]:
    out: dict[str, int] = {}
    for line in text.splitlines():
        parts = line.split()
        if len(parts) == 2:
            try:
                out[parts[0]] = int(parts[1])
            except ValueError:
                pass
    return out


def read_cgroup_stats(cg_dir: Path) -> dict:
    mem_max_raw = read_text(cg_dir / "memory.max")
    swap_max_raw = read_text(cg_dir / "memory.swap.max")
    cpu_max_raw = read_text(cg_dir / "cpu.max")
    mem_peak = int(read_text(cg_dir / "memory.peak"))
    mem_events = parse_kv(read_text(cg_dir / "memory.events"))
    cpu_stat = parse_kv(read_text(cg_dir / "cpu.stat"))
    return {
        "path": str(cg_dir),
        "memory_max_bytes": int(mem_max_raw) if mem_max_raw.isdigit() else mem_max_raw,
        "memory_swap_max": swap_max_raw,
        "cpu_max": cpu_max_raw,
        "memory_peak_bytes": mem_peak,
        "memory_events": mem_events,
        "cpu_stat": cpu_stat,
        "oom_detected": any(
            mem_events.get(k, 0) > 0 for k in ("oom", "oom_kill", "oom_group_kill")
        ),
    }


def dir_size_bytes(target: Path) -> int:
    if not target.exists():
        return 0
    if target.is_file() or target.is_symlink():
        try:
            return target.lstat().st_size
        except OSError:
            return 0
    total = 0
    stack = [target]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                for entry in it:
                    if entry.name in {"vendor_upstream", ".lake"}:
                        continue
                    try:
                        if entry.is_symlink():
                            total += entry.stat(follow_symlinks=False).st_size
                        elif entry.is_dir(follow_symlinks=False):
                            stack.append(Path(entry.path))
                        elif entry.is_file(follow_symlinks=False):
                            total += entry.stat(follow_symlinks=False).st_size
                    except OSError:
                        pass
        except OSError:
            pass
    return total


def resolve_and_verify_cgroups() -> tuple[Path, Path]:
    cg_rel = ""
    for line in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
        if line.startswith("0::"):
            cg_rel = line.split("::", 1)[1].strip()
            break
    if not cg_rel:
        raise RuntimeError("failed to resolve cgroup v2 path from /proc/self/cgroup")
    scope_dir = Path("/sys/fs/cgroup" + cg_rel)
    slice_dir = scope_dir.parent
    if slice_dir.name != EXPECTED_SLICE:
        raise RuntimeError(f"parent cgroup slice mismatch: {slice_dir.name!r} != {EXPECTED_SLICE!r}")
    for label, d in (("scope", scope_dir), ("shared_slice", slice_dir)):
        st = read_cgroup_stats(d)
        if (
            st["memory_max_bytes"] != EXPECTED_MEM_MAX
            or st["memory_swap_max"] != EXPECTED_SWAP_MAX
            or st["cpu_max"] != EXPECTED_CPU_MAX
        ):
            raise RuntimeError(
                f"{label} cgroup limits mismatch: mem={st['memory_max_bytes']}, "
                f"swap={st['memory_swap_max']}, cpu={st['cpu_max']}"
            )
    return scope_dir, slice_dir


def load_prior_cpu_seconds(ledger_path: Path) -> float:
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a+", encoding="utf-8") as fp:
        fcntl.flock(fp.fileno(), fcntl.LOCK_EX)
        fp.seek(0)
        raw = fp.read().strip()
        if not raw:
            data = {
                "baseline_cpu_seconds": BASELINE_PRIOR_CPU_SECONDS,
                "entries": [],
            }
            fp.seek(0)
            fp.truncate()
            fp.write(json.dumps(data, indent=2) + "\n")
            fp.flush()
        else:
            data = json.loads(raw)
        prior = float(data.get("baseline_cpu_seconds", 0.0)) + sum(
            float(e.get("usage_cpu_seconds", 0.0)) for e in data.get("entries", [])
        )
        fcntl.flock(fp.fileno(), fcntl.LOCK_UN)
    return prior


def append_ledger_entry(ledger_path: Path, entry: dict) -> tuple[float, float]:
    with ledger_path.open("a+", encoding="utf-8") as fp:
        fcntl.flock(fp.fileno(), fcntl.LOCK_EX)
        fp.seek(0)
        raw = fp.read().strip()
        if raw:
            data = json.loads(raw)
        else:
            data = {"baseline_cpu_seconds": BASELINE_PRIOR_CPU_SECONDS, "entries": []}
        prior = float(data.get("baseline_cpu_seconds", 0.0)) + sum(
            float(e.get("usage_cpu_seconds", 0.0)) for e in data.get("entries", [])
        )
        data.setdefault("entries", []).append(entry)
        new_total = prior + float(entry.get("usage_cpu_seconds", 0.0))
        data["cumulative_cpu_seconds"] = round(new_total, 6)
        data["cumulative_cpu_hours"] = round(new_total / 3600.0, 9)
        fp.seek(0)
        fp.truncate()
        fp.write(json.dumps(data, indent=2) + "\n")
        fp.flush()
        fcntl.flock(fp.fileno(), fcntl.LOCK_UN)
    return prior, new_total


def main() -> int:
    cmd = sys.argv[1:]
    scope_dir, slice_dir = resolve_and_verify_cgroups()
    ledger_path = Path(os.environ["TAMMES17_LEDGER_PATH"])
    budget_seconds = float(os.environ["TAMMES17_BUDGET_SECONDS"])
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    exec_lock_path = Path(str(ledger_path) + ".exec.lock")

    with exec_lock_path.open("a+", encoding="utf-8") as exec_lock_fp:
        # Hold exclusive lock across budget check, child run, and ledger update so
        # concurrent workers sharing the same ledger cannot double-spend remaining budget.
        fcntl.flock(exec_lock_fp.fileno(), fcntl.LOCK_EX)
        try:
            prior_cpu_s = load_prior_cpu_seconds(ledger_path)
            slice_cpu_start_s = (
                parse_kv(read_text(slice_dir / "cpu.stat")).get("usage_usec", 0) / 1e6
            )

            start_ns = time.monotonic_ns()
            budget_exceeded = False
            rc = 0

            if prior_cpu_s >= budget_seconds:
                budget_exceeded = True
                rc = 124
                sys.stderr.write(
                    f"ERROR: cumulative Stage 0 CPU ({prior_cpu_s:.2f}s) already reached budget ({budget_seconds:.2f}s)\n"
                )
            else:
                proc = subprocess.Popen(cmd, start_new_session=True)
                while True:
                    ret = proc.poll()
                    scope_cpu_s = (
                        parse_kv(read_text(scope_dir / "cpu.stat")).get("usage_usec", 0) / 1e6
                    )
                    slice_cpu_now_s = (
                        parse_kv(read_text(slice_dir / "cpu.stat")).get("usage_usec", 0) / 1e6
                    )
                    slice_delta_s = max(0.0, slice_cpu_now_s - slice_cpu_start_s)
                    used_s = max(scope_cpu_s, slice_delta_s)
                    if prior_cpu_s + used_s >= budget_seconds:
                        budget_exceeded = True
                        sys.stderr.write(
                            f"ERROR: cumulative CPU {prior_cpu_s + used_s:.2f}s (scope={scope_cpu_s:.2f}s, "
                            f"slice_delta={slice_delta_s:.2f}s) reached budget "
                            f"{budget_seconds:.2f}s; terminating process group {proc.pid}\n"
                        )
                        try:
                            os.killpg(proc.pid, signal.SIGTERM)
                        except ProcessLookupError:
                            pass
                        deadline = time.monotonic() + 2.0
                        while proc.poll() is None and time.monotonic() < deadline:
                            time.sleep(0.05)
                        if proc.poll() is None:
                            try:
                                os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            proc.wait()
                        rc = 124
                        break
                    if ret is not None:
                        rc = ret
                        break
                    time.sleep(0.1)

            end_ns = time.monotonic_ns()
            scope_stats = read_cgroup_stats(scope_dir)
            slice_stats = read_cgroup_stats(slice_dir)
            scope_cpu_s = scope_stats["cpu_stat"].get("usage_usec", 0) / 1e6
            slice_cpu_s = slice_stats["cpu_stat"].get("usage_usec", 0) / 1e6
            oom_detected = bool(scope_stats["oom_detected"] or slice_stats["oom_detected"])
            ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

            prior_locked, new_total_s = append_ledger_entry(
                ledger_path,
                {
                    "timestamp_utc": ts_utc,
                    "command": cmd,
                    "exit_code": rc,
                    "usage_cpu_seconds": round(scope_cpu_s, 6),
                    "budget_exceeded": budget_exceeded,
                    "oom_detected": oom_detected,
                },
            )
        finally:
            fcntl.flock(exec_lock_fp.fileno(), fcntl.LOCK_UN)

    telemetry_out = os.environ.get("TAMMES17_TELEMETRY_OUT", "")
    if telemetry_out:
        repo_root = Path(os.environ["TAMMES17_REPO_ROOT"])
        disk_paths_raw = os.environ.get("TAMMES17_DISK_PATHS", "outputs/raw:build:results")
        per_dir_bytes = {}
        tracked_total = 0
        for rel in [p for p in disk_paths_raw.split(":") if p]:
            target = (repo_root / rel) if not Path(rel).is_absolute() else Path(rel)
            b = dir_size_bytes(target)
            per_dir_bytes[rel] = b
            tracked_total += b
        fs_usage = shutil.disk_usage(repo_root)
        telemetry = {
            "timestamp_utc": ts_utc,
            "slice_name": EXPECTED_SLICE,
            "command": cmd,
            "exit_code": rc,
            "wall_seconds": round((end_ns - start_ns) / 1e9, 6),
            "usage_cpu_seconds": round(scope_cpu_s, 6),
            "usage_cpu_hours": round(scope_cpu_s / 3600.0, 9),
            "slice_usage_cpu_seconds": round(slice_cpu_s, 6),
            "slice_usage_cpu_hours": round(slice_cpu_s / 3600.0, 9),
            "prior_cumulative_cpu_seconds": round(prior_locked, 6),
            "new_cumulative_cpu_seconds": round(new_total_s, 6),
            "new_cumulative_cpu_hours": round(new_total_s / 3600.0, 9),
            "budget_seconds": budget_seconds,
            "budget_exceeded": budget_exceeded,
            "oom_detected": oom_detected,
            "scope": scope_stats,
            "shared_slice": slice_stats,
            "disk_usage": {
                "directories_bytes": per_dir_bytes,
                "tracked_total_bytes": tracked_total,
                "filesystem_total_bytes": fs_usage.total,
                "filesystem_used_bytes": fs_usage.used,
                "filesystem_free_bytes": fs_usage.free,
            },
        }
        out_path = Path(telemetry_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(telemetry, indent=2) + "\n", encoding="utf-8")

    return rc


if __name__ == "__main__":
    sys.exit(main())
' "$@"
