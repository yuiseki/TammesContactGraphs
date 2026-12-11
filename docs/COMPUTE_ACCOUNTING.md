# Platform-Independent Stage 0 Compute Accounting

This document defines the portable Stage 0 compute accounting architecture for `TammesContactGraphs`, enabling consistent CPU accounting and budget enforcement across **Linux**, **macOS**, and **GitHub Actions** without requiring access to a specific Linux host.

## 1. Four-Layer Architecture

Compute governance is separated into four independent layers:

1. **Resource Measurement (Environment-Specific)**
   - **Linux**: `scripts/run_in_shared_cgroup.sh` reads kernel cgroup v2 `cpu.stat` (`usage_usec`) and `memory.peak` from `app-tammes17research.slice` and writes per-run telemetry JSON files.
   - **macOS & Linux portable wrapper**: `scripts/run_measured.py` measures child and waited-descendant `user + sys` CPU time and `ru_maxrss` via `resource.getrusage(resource.RUSAGE_CHILDREN)` (matching `/usr/bin/time -l` on macOS, where `ru_maxrss` is reported in bytes, and KiB on Linux). A `try/finally` block guarantees recording on non-zero exit codes, `KeyboardInterrupt`, and `SIGTERM`.
   - **GitHub Actions**: `scripts/verify_lean_ci.sh` invokes `scripts/run_measured.py` to write `$RUNNER_TEMP/lean-verification-logs/metrics.jsonl` and uploads logs as workflow artifacts.

2. **Resource Enforcement (Environment-Specific)**
   - **Linux**: `scripts/run_in_shared_cgroup.sh` retains its existing cgroup v2 limits (`MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`, `taskset -c 0,1`, watchdog cap `35400.0 s`) without weakening them.
   - **macOS**: macOS does **not** provide Linux `systemd-run` cgroup v2 kernel-enforced mid-run hard RAM kill (`MemoryMax=8G`, `MemorySwapMax=0`) or hard CPU quota throttling (`CPUQuota=400%`). Enforcement on macOS therefore consists of:
     - Serial execution (never overlapping heavy Lean builds or Python sweeps),
     - Advisory thread capping (`LEAN_NUM_THREADS=2`),
     - Pre-execution budget verification (`python3 scripts/stage0_ledger.py preflight`).
   - **GitHub Actions**: Enforced by workflow job timeout (`timeout-minutes: 90`) and `LEAN_NUM_THREADS=2`.

3. **Accounting (Portable, Git-Tracked)**
   - **Authoritative project-wide ledger**: `results/stage0_cpu_ledger.json` (`schema_version: 1`).
   - Replaces Linux-host-only `outputs/raw/stage0_cpu_ledger.json` as the sole project-wide authoritative source.
   - Stores only normalized, privacy-safe records (no secrets, no absolute local paths, no personal hostnames, no raw logs).
   - Operates under a **single-writer sequential assumption**: heavy jobs and ledger updates are executed serially on a working branch. If parallel branches both append to `results/stage0_cpu_ledger.json`, resolve Git merge conflicts by preserving all unique `run_id` entries and re-running `python3 scripts/stage0_ledger.py validate`.

4. **Budget Policy (Portable CLI)**
   - Implemented in `scripts/stage0_ledger.py`.
   - Preserves the shared local Stage 0 cap (**`10.0` CPU-hours = `36000.0 s`**) and M6 caps (**`4.0` CPU-h Lean + `1.0` CPU-h pilot = `5.0` CPU-h**).
   - Keeps **`github_actions_ci`** strictly separate from **`local_stage0`**.
   - Never treats unmeasured/unconfirmed periods as `0`, never records estimates as `measured`, and **blocks mission preflight (`BLOCKED_UNCERTAIN_BUDGET`)** whenever unresolved `local_stage0` unmeasured gaps exist.

## 2. Ledger Schema & Deduplication Rules

Each entry in `results/stage0_cpu_ledger.json` (`records[]`) has:

- `run_id`: globally unique identifier (duplicates are rejected by validation).
- `record_kind`:
  - `run`: an individual measured command execution (including failed builds with `exit_code != 0`).
  - `cumulative_snapshot`: a historical cumulative checkpoint (e.g., Linux shared-cgroup cumulative totals).
  - `unmeasured_gap`: an unmeasured or unconfirmed period/run (`measurement_status` MUST be `"unmeasured"` and `cpu_seconds` MUST be `null`).
- `budget_category`: `"local_stage0"` or `"github_actions_ci"`.
- `platform`: `"linux"`, `"macos"`, or `"github_actions"`.
- `measurement_status`: `"measured"`, `"estimated"`, `"mixed_measured_and_estimated"`, or `"unmeasured"`.
- `superseded_by`: allowed only on `cumulative_snapshot` records to reference a later `cumulative_snapshot` that already incorporates it. Superseded snapshots are retained for auditability and excluded from totals to prevent double-counting.

## 3. Historical Reconciliation Rules

- **M1 pre-ledger baseline (`907.12 s`)**: Already included inside both the `4589.347602 s` handoff snapshot and the `5092.570875 s` latest Linux snapshot (`measurement_status: "mixed_measured_and_estimated"`). Never added again.
- **Linux snapshots**: `linux-20261208T051554Z-handoff-snapshot` (`4589.347602 s`) is marked `superseded_by: "linux-20261208T070526Z-latest-snapshot"` (`5092.570875 s`), so Linux confirmed spend is `5092.570875 s` (`1.414603 CPU-h`), not their sum.
- **macOS history**: All `91` `/usr/bin/time -l` runs recorded in `INDEX.md` Section 7 (`1153.48 s` total CPU, including all `30` failed builds totaling `562.76 s`) are migrated as individual `run` records.
- **Unmeasured / unconfirmed local gaps**:
  - `linux-unconfirmed-post-20261208T070526Z`: Linux host period after commit `a0a369f` (host-local `outputs/raw/stage0_cpu_ledger.json` is not accessible from macOS).
  - `macos-unmeasured-pr1-unit-a1`: PR #1 (`e9fd31e`) macOS build/audit run before `/usr/bin/time -l` logging began.
  - `macos-unmeasured-pr6-ci-setup`: PR #6 (`43e94a7..925bd14`) local macOS CI-setup verification runs.
- **GitHub Actions CI**: Recorded under `budget_category: "github_actions_ci"` (`gha-ci-pr6-to-pr13-uncollected`) and excluded from local Stage 0 totals and local preflight decisions.

## 4. Standard Commands

```bash
# Run any local command on macOS or Linux and record CPU into the portable ledger:
LEAN_NUM_THREADS=2 python3 scripts/run_measured.py \
  --step lake-build \
  --mission M6 \
  --ledger results/stage0_cpu_ledger.json \
  -- lake build TammesContactGraphs.GlobalOpt.Completeness

# Validate ledger schema, deduplication, and path hygiene:
python3 scripts/stage0_ledger.py validate

# Print full Stage 0 compute accounting report (text / json / markdown):
python3 scripts/stage0_ledger.py report
python3 scripts/stage0_ledger.py report --format markdown

# Run M6 start-of-mission preflight check (5.0 CPU-h = 4.0 Lean + 1.0 pilot):
python3 scripts/stage0_ledger.py preflight --mission M6 --required-cpu-hours 5.0
```

- **Interrupt / descendant cleanup**: `scripts/run_measured.py` launches each command in its own POSIX session/process group (`start_new_session=True`) and terminates the entire process group (`os.killpg` with `SIGTERM` → `SIGKILL` escalation) on `KeyboardInterrupt` or `SIGTERM` so child/grandchild workers do not survive as orphans.

## 5. Measured vs. Estimated vs. Human-Approved Reserves (`reconciliations[]`)

`scripts/stage0_ledger.py` strictly separates three accounting quantities and **never** labels a remaining budget that includes estimated baselines or accounting reserves as strictly measured:

1. **Measured only** (`measurement_status == "measured"`): directly measured runs.
2. **Mixed / Estimated** (`mixed_measured_and_estimated`, `estimated`): e.g., the Linux cumulative snapshot (`5092.570875 s`), which includes the `907.12 s` M1 pre-ledger baseline (`~900 s` estimated + `7.12 s` measured).
3. **Human-Approved Accounting Reserves** (`reconciliations[]`): optional, human-approved entries covering specific `local_stage0` `unmeasured_gap` IDs without fabricating measurements. `results/stage0_cpu_ledger.json` ships with `"reconciliations": []`; reserve amounts are never decided unilaterally by an agent.

Minimal schema for a human-approved reconciliation entry:

```json
{
  "reconciliation_id": "human-approval-YYYY-MM-DD-stage0-transition",
  "covers_gap_ids": ["linux-unconfirmed-post-20261208T070526Z"],
  "reserved_cpu_seconds": 1800.0,
  "approved_by": "<human-name>",
  "approval_ref": "<PR-or-issue-URL>",
  "approved_utc": "2026-12-11T00:00:00Z",
  "notes": "Human-approved conservative accounting reserve."
}
```

### Preflight Exit Codes

| Exit Code | Verdict | Meaning |
|---:|---|---|
| `0` | `APPROVED` | Ledger valid, zero unresolved local unmeasured gaps, and remaining Stage 0 budget >= required budget (explicitly labeled as `strictly_measured_only` or `measured_plus_estimates_and_reserves`). |
| `2` | `BLOCKED_INVALID_LEDGER` | Ledger missing, malformed JSON, schema violation, duplicate `run_id`, cycle, or path-hygiene violation. |
| `3` | `BLOCKED_UNCERTAIN_BUDGET` | Confirmed local spend is below cap, but unresolved `local_stage0` unmeasured/unconfirmed gaps make remaining budget uncertain. Human reconciliation or an approved accounting reserve is required before starting. |
| `4` | `BLOCKED_INSUFFICIENT_BUDGET` | Effective remaining Stage 0 budget (after confirmed spend and approved reserves) is below the mission's required CPU-hours. |
