#!/usr/bin/env bash
# Enforce shared cgroup v2 limits (MemoryMax=8G, MemorySwapMax=0, CPUQuota=400%)
# across all research workers and child processes under a shared systemd user slice,
# and record telemetry (memory.peak, cpu.stat, disk usage, OOM events).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SLICE="${TAMMES17_RESEARCH_SLICE:-app-tammes17research.slice}"
TELEMETRY_OUT=""
DISK_PATHS="outputs:build:results"

usage() {
  cat >&2 <<'EOF'
Usage: run_in_shared_cgroup.sh [--telemetry-out PATH] [--disk-paths P1:P2] [--slice SLICE] -- CMD [ARGS...]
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
    --slice)
      [[ $# -ge 2 ]] || usage
      SLICE="$2"
      shift 2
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

if ! command -v systemd-run >/dev/null 2>&1 || ! command -v systemctl >/dev/null 2>&1; then
  echo "ERROR: systemd-run and systemctl are required to enforce shared cgroup limits" >&2
  exit 1
fi

# Apply shared MemoryMax=8G, MemorySwapMax=0, CPUQuota=400% to the parent slice.
# Because --runtime is used, limits apply immediately across all workers/children in the slice.
systemctl --user set-property --runtime "$SLICE" \
  MemoryMax=8G MemorySwapMax=0 CPUQuota=400% MemoryAccounting=yes CPUAccounting=yes

if [[ -n "$TELEMETRY_OUT" ]]; then
  mkdir -p "$(dirname "$TELEMETRY_OUT")"
fi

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
    TAMMES17_REPO_ROOT="$ROOT" \
    bash -c '
set -u
export PYTHONPYCACHEPREFIX="${PYTHONPYCACHEPREFIX:-/tmp/pycache}"

start_ns=$(date +%s%N)
set +e
"$@"
rc=$?
set -e
end_ns=$(date +%s%N)

if [[ -n "${TAMMES17_TELEMETRY_OUT:-}" ]]; then
  python3 - "$rc" "$start_ns" "$end_ns" "$@" <<'"'"'PYEOF'"'"'
import json
import os
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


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


rc = int(sys.argv[1])
start_ns = int(sys.argv[2])
end_ns = int(sys.argv[3])
cmd = sys.argv[4:]

cg_rel = ""
for line in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
    if line.startswith("0::"):
        cg_rel = line.split("::", 1)[1].strip()
        break

if not cg_rel:
    raise RuntimeError("failed to resolve cgroup v2 path from /proc/self/cgroup")

scope_dir = Path("/sys/fs/cgroup" + cg_rel)
slice_dir = scope_dir.parent

scope_stats = read_cgroup_stats(scope_dir)
slice_stats = read_cgroup_stats(slice_dir)

repo_root = Path(os.environ["TAMMES17_REPO_ROOT"])
disk_paths_raw = os.environ.get("TAMMES17_DISK_PATHS", "outputs:build:results")
per_dir_bytes: dict[str, int] = {}
total_tracked_bytes = 0
for rel in [p for p in disk_paths_raw.split(":") if p]:
    target = (repo_root / rel) if not Path(rel).is_absolute() else Path(rel)
    if target.exists():
        out = subprocess.check_output(["du", "-sb", str(target)], text=True)
        b = int(out.split()[0])
    else:
        b = 0
    per_dir_bytes[rel] = b
    total_tracked_bytes += b

fs_usage = shutil.disk_usage(repo_root)
scope_cpu_us = scope_stats["cpu_stat"].get("usage_usec", 0)
slice_cpu_us = slice_stats["cpu_stat"].get("usage_usec", 0)

telemetry = {
    "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "slice_name": os.environ["TAMMES17_RESEARCH_SLICE"],
    "command": cmd,
    "exit_code": rc,
    "wall_seconds": round((end_ns - start_ns) / 1e9, 6),
    "usage_cpu_seconds": round(scope_cpu_us / 1e6, 6),
    "usage_cpu_hours": round(scope_cpu_us / 3.6e9, 9),
    "slice_usage_cpu_seconds": round(slice_cpu_us / 1e6, 6),
    "slice_usage_cpu_hours": round(slice_cpu_us / 3.6e9, 9),
    "oom_detected": bool(scope_stats["oom_detected"] or slice_stats["oom_detected"]),
    "scope": scope_stats,
    "shared_slice": slice_stats,
    "disk_usage": {
        "directories_bytes": per_dir_bytes,
        "tracked_total_bytes": total_tracked_bytes,
        "filesystem_total_bytes": fs_usage.total,
        "filesystem_used_bytes": fs_usage.used,
        "filesystem_free_bytes": fs_usage.free,
    },
}

out_path = Path(os.environ["TAMMES17_TELEMETRY_OUT"])
out_path.parent.mkdir(parents=True, exist_ok=True)
out_path.write_text(json.dumps(telemetry, indent=2) + "\n", encoding="utf-8")
PYEOF
fi

exit "$rc"
' _ "$@"
