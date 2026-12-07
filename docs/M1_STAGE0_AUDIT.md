# Mission M1 Stage 0 Audit Report (`N = 15, 16` Pipelines & `N = 12..14` Controls)

Date: 2026-12-07 UTC (updated after engineering hardening and OpenAI ChatGPT GPT-6.2 audit handoff prep).
Scope: Stage 0 pilot of `tammes-17-M1` (**~0.252 CPU-hours cumulative** across initial controls and small regression runs; shared Stage 0 cap `≤ 10` CPU-hours across all missions).
Classification rule: Every claim below is tagged `[FACT]` (directly observed/executed here) or `[INFERENCE]` (extrapolation / judgement).

---

## 1. Control Reproduction & Independent Filter Verification (`N = 12, 13, 14`)

> **Important methodological distinction (`[FACT]`)**:
> Our Stage 0 cross-checks (`independent_class_filter.c` and streaming `independent_planar_check.py`) are **independent class and invariant filters** inspecting existing `>>planar_code<<` streams emitted by `plantri` or `tfilter`. They verify that filtering agrees with `plantri_md5 -p -f6` and `tfilter`, **NOT** that `plantri 5.8`'s underlying planar graph enumeration is complete (an independent graph generator was not implemented in Stage 0).

### 1.1 Independent Class Filter vs. `plantri_md5 -p -f6` (`n = 8..12`) `[FACT]`

We compiled a standalone C verifier ([`scripts/independent_class_filter.c`](../scripts/independent_class_filter.c)) that reads unfiltered `plantri -p <n>` output (no `-f6`, no `plantri_md5` plugin), independently validates degrees `∈ {3, 4, 5}`, walks faces from the rotation system to check face lengths `∈ {3, 4, 5, 6}`, verifies `V - E + F = 2`, and checks vertex 3-connectivity via all `(u, v)` deletion BFS passes.

| `n` | Raw `plantri -p` graphs | Independent C class count | `plantri_md5 -p -f6` count | Exact bin split `[triquad, pent, hex]` | Agreement |
|---:|---:|---:|---:|---|---|
| 8 | 257 | 151 | 151 | `[99, 48, 4]` | Exact `[FACT]` |
| 9 | 2,606 | 1,006 | 1,006 | `[452, 490, 64]` | Exact `[FACT]` |
| 10 | 32,300 | 8,150 | 8,150 | `[2394, 4757, 999]` | Exact `[FACT]` (+ streaming Python filter matches `8150` `[2394, 4757, 999]`) |
| 11 | 440,564 | 68,728 | 68,728 | `[12250, 43008, 13470]` | Exact `[FACT]` |
| 12 | 6,384,634 | 606,838 | 606,838 | `[64939, 376331, 165568]` | Exact `[FACT]` |

### 1.2 Stage-A (`plantri_md5` + `tfilter`) Controls for `N = 15` and `N = 16` `[FACT]`

Measured initial Stage 0 runs (`scripts/run_m1_stage0_controls.sh`, summary in [`results/m1_stage0_controls.json`](../results/m1_stage0_controls.json)):

| Target | `n` (`k = N - n`) | Class graphs | `tfilter` survivors | Wall time | `plantri_md5` CPU | `us / graph` | Upstream comparison |
|---|---:|---:|---:|---:|---:|---:|---|
| `N = 15` (`params15ft.txt`) | 12 (`k=3`) | 606,838 | 5 | 2.86 s | 2.76 s | 4.72 | Matches `mt0-svg` `k3 0/1` SHA-256 `bdde51dd...84350` bit-for-bit `[FACT]` |
| `N = 15` (`params15ft.txt`) | 13 (`k=2`) | 5,447,863 | 441 | 41.33 s | 39.94 s | 7.59 | Matches `mt0-svg` `k2 0/1` SHA-256 `68e81dd3...7c6c1` bit-for-bit `[FACT]` |
| `N = 16` (`params16ft.txt`) | 12 (`k=4`) | 606,838 | 1 | 2.55 s | 2.54 s | 4.20 | Matches Kępiński Table 3.1 (`1` survivor) `[FACT]` |
| `N = 16` (`params16ft.txt`) | 13 (`k=3`) | 5,447,863 | 19 | 41.68 s | 39.97 s | 7.65 | Matches Kępiński Table 3.1 (`19` survivors) `[FACT]` |
| `N = 16` (`params16ft.txt`) | 14 (`k=2`) | 49,661,857 | 5,215 | 691.69 s | 650.97 s | 13.93 | Matches Kępiński Table 3.1 (`5,215` survivors) `[FACT]` |

All `5` (`N15_n12`), `441` (`N15_n13`), `1` (`N16_n12`), `19` (`N16_n13`), and `5,215` (`N16_n14`) survivors passed our independent Python **streaming** `planar_code` filter (`scripts/independent_planar_check.py`, single-pass chunked read + incremental SHA-256 with zero `read_bytes()`) for 3-connectivity, Euler formula, degree/face bounds, and `hex_count ≥ k` `[FACT]`.

### 1.3 Shared Cgroup Enforcement, Telemetry & Test Separation `[FACT]`

1. **Shared resource slice**: [`scripts/run_in_shared_cgroup.sh`](../scripts/run_in_shared_cgroup.sh) binds every research worker and child process to a single shared systemd user slice (`app-tammes17research.slice`) enforcing `MemoryMax=8G` (`8589934592` bytes), `MemorySwapMax=0`, and `CPUQuota=400%` (`400000 100000`) at both slice and child-scope levels, and records `memory.peak`, `cpu.stat`, `memory.events`/OOM status, and `disk_usage` as JSON.
2. **Test suite separation**:
   - [`tests/test_record_consistency.py`](../tests/test_record_consistency.py) validates JSON/SHA-256/literature consistency of `results/m1_stage0_controls.json`, verifies removal of `read_bytes(`, and tests streaming error/3-connectivity handling on synthetic `.pc` fixtures.
   - [`tests/test_small_reproduction.py`](../tests/test_small_reproduction.py) executes live shared-cgroup enforcement checks, live `plantri -p` vs `plantri_md5` comparisons at `n = 8, 9`, and streaming re-verification of existing `.pc` files (`raw_n10.pc`, `N15_n12.pc`..`N16_n14.pc`) without re-running the `49.66M`-graph enumeration.
3. **Measured small-regression telemetry** ([`results/m1_stage0_regression_telemetry.json`](../results/m1_stage0_regression_telemetry.json), `Ran 6 tests in 4.143s OK`):
   - `scope.usage_cpu_seconds`: `4.191749 s` (`0.001164` CPU-hours); `scope.memory_peak_bytes`: `24,592,384` bytes (~`23.5 MiB`).
   - `shared_slice.cpu_stat.usage_usec`: `6,985,988` (`6.985988 s` = `0.001941` CPU-hours, covering both `--mode small` pre-check and the 6-test suite); `shared_slice.memory_peak_bytes`: `29,650,944` bytes (~`28.3 MiB`).
   - `oom_detected`: `false`; `disk_usage.tracked_total_bytes`: `2,046,298` bytes (~`1.95 MiB`); `filesystem_free_bytes`: `848,598,581,248` bytes.
4. **Cumulative Stage 0 CPU consumption**:
   - Initial Stage 0 controls (`n = 8..14`, prior to shared-slice telemetry wrapper): **~0.25 CPU-hours** estimated (`plantri_md5` self-reported `736.18 s` across `N15/N16` controls plus `~6.5 s` for `n = 8..12`, `tfilter`, `C`/Python filters, and builds; `memory.peak`/`cpu.stat` were not captured then).
   - Shared-slice small regression & telemetry checks: **`0.0020` CPU-hours** (`7.12 s` cumulative on `app-tammes17research.slice` including wrapper check).
   - **Total cumulative Stage 0 CPU**: **~0.252 CPU-hours** out of the shared **`10` CPU-hours** cap across all missions (~`9.75` CPU-hours remaining).

---

## 2. Audit Verdict: `N = 15` (`mt0-svg/tammes-15`)

- **Repository / Tag / DOI**: `mt0-svg/tammes-15`, `v1.4.0` (`d7d3d1bd83736fe170a3e1b98ec9f8fb2362c5af`), Zenodo `10.5281/zenodo.23450670`, Apache-2.0 (`[FACT]`).
- **What Lean proves**: From explicit computational hypotheses (`EnumComplete L`, `ProgTreesDom L N`, `Impl N`, plus `killed_of_progTreesDom`), Lean 4 proves `T(15) = arccos(u_15) ≈ 53.65785°` (unique root in `(1/2, 7/10)` of `13u^5 - u^4 + 6u^3 + 2u^2 - 3u - 1`) and exact classification up to `O(3)` into `C1` and `C3` with non-isomorphic contact graphs `[FACT]`.
- **What is computed externally**:
  1. `plantri_md5 -p -f6` class enumeration (`457,548,213` graphs at `n=15`, `49,661,857` at `n=14`, `5,447,863` at `n=13`, `606,838` at `n=12`) `[FACT]`.
  2. First-level `tfilter` reduction (`435,263 + 26,994 + 441 + 5 = 462,703` survivors) + second-level `tdeep` interval search trees archived in Zenodo release tarballs and replayed in CI (`code/rerun.sh`, Comparator `nanoda` check) `[FACT]`.
- **Audit gaps / caveats**:
  1. The graph enumeration hypothesis (`EnumComplete`) rests on `plantri` 5.8 + `plantri_md5.c` (unconditional verification of `plantri` completeness itself is external to Lean) `[FACT]`.
  2. `Tammes15/Vendor/EM8/` is extracted from `lukasliehr/Energy-Minimization-8-Points` (`50d14bc`) which carries NO license file — therefore our `N = 17` formalization MUST NOT copy `EM8` (we already have independent proofs of Girard's theorem and Fejes Tóth in `LeanGeodesy` / `LeanSphericalCovering`) `[FACT]`.
  3. Reusability of structure proofs (`TwoConn/Contact.lean`, `TwoConn/Main.lean`, `FaceChain/ThreeConn.lean`): inspection confirms they hold for any `d ∈ (0, π/2)` WITHOUT `7 d > 2π`; only `FaceChain/Sizes.lean` uses `7 d > 2π` to exclude `m ≥ 7` faces `[FACT]`.
- **Audit conclusion**: **Methodologically sound as stated (conditional on `plantri` completeness and recorded certificate tree replays)**, modulo independent full-archive CI replay (`Stage 1` if desired) and licensing isolation from `EM8` `[INFERENCE]`.

---

## 3. Audit Verdict: `N = 16` (K. Kępiński Proof Candidate)

- **Archive**: `doi:10.5281/zenodo.23312437`, Apache-2.0, `tammes16-n16-package-v1.0.zip` + `tammes16-paper-draft.pdf` `[FACT]`.
- **What is verified in the package**:
  - `plantri -p 16` unrestricted read checked against `A000944` (`387,591,510,244` graphs; `4,256,414,982` in class across 4000 parts) `[FACT]`.
  - Level-1 survivors (`3,528,656` for `n = 14..16`, `19` for `n = 13`, `1` for `n = 12`) checked by `tfilter`, second-level `tdeep`, independent Python/FLINT checker (`3,593,867` trees), `g1filt` (`G1`), deterministic `G2` reruns on 18 parts, `g3hex` (`G3`) for R3/R4 rattler lemmas, and Comparator checks on `Tammes16.reduction` / `fejesToth_bound` / `unique16` `[FACT]`.
- **Verified gaps / caveats explicitly recorded in `review/SELF-AUDIT.md` & `review/FINAL-AUDIT.md`**:
  1. **Unreviewed candidate**: Explicitly carries zero external human or peer review `[FACT]`.
  2. **Certificate trees not archived (`G5`)**: The ~`3.59M` second-level trees are not stored in the Zenodo archive (only digests and scripts), so reproducing Level 2 + MPFR requires regenerating the search `[FACT]`.
  3. **MPFR replay is a 5% sample + tail**: Gate `(l)` replays a 5% random sample (`181,326` graphs) plus all `86` tail graphs (`141.7` core-hours), with the hardest tail graph `t16-1000-259-2621` requiring `79,773 s` (`~22.2 h`) in attempt `t16g4tm3`; ~95% of main-part trees are verified by `impl1` replay and the Python checker (not MPFR) `[FACT]`.
  4. **`n = 13` manual closure outside main join**: Main join runs `--no-low` for `n = 12, 13`; `n = 13` rests on `n13-closure.md` (`15` killed deterministically + MPFR verified, `4` remaining closed with R3/R4) executed manually outside `t16final.py` `[FACT]`.
  5. **`g1filt` differs from `tfilter`**: `g1filt.c` ties opposite rhombus angles equal by default (valid geometrically, killing `25,512` more graphs than `tfilter`), so `G1` verifies soundness against a stronger filter rather than bit-identical conditions `[FACT]`.
  6. **Single-machine / lab dependency**: `D1`, `D4` (`exact16.md`), `tfilter`/`plantri` completeness, and the prose-to-Lean alignment (`RelSys`, `HexChoice`) have only internal agent audits `[FACT]`.
- **Audit conclusion**: **No falsifying flaw found in Stage 0 controls (`n = 12, 13, 14` counts reproduce cleanly), but `N = 16` remains a Conditional Proof Candidate with `G5` (tree archive) and external verification open** `[INFERENCE]`.

---

## 4. Measured Extrapolation & Stage 1 Budget Estimate `[INFERENCE]`

From our measured Stage 0 rate (`13.93 us/graph` single-thread at `n = 14`, dominated by `plantri_md5 -p -f6`):

| Workload | Graph count | Estimated Stage A (`plantri_md5 + tfilter`) CPU-hours | Recorded Upstream Level 2 + Verification Cost |
|---|---:|---|---|
| Re-run `N = 15` Stage A (`k=0..3`) | `513,267,371` | **~2.0 CPU-hours** (excl. Level 2 replay) | Full replay CI from Zenodo `tammes15-certificates.tar.xz`: ~2.6 core-hours (`3 × 53 min`) `[FACT]` |
| Re-run `N = 16` Stage A (`n=15,16`) | `4.71 × 10^9` | **~18–22 CPU-hours** | Full Level 2 + checker + 5% MPFR: **`756+` core/unit-hours** `[FACT]` |
| Unpruned `N = 17` (`plantri -p -f6`, `n=17`) | `~4.0 × 10^{10}` (×9.3 est.) | **~155 CPU-hours** (enumeration alone) | Unpruned Level 2 + verification: **~6,000–15,000+ core-hours** `[INFERENCE]` |

---

## 5. Remaining Open Audit Issues `[FACT]`

1. **Enumeration completeness not independently generated**: Stage 0 checked `plantri` output using independent C and Python class/invariant filters, NOT an independent planar-graph generator. Any unconditional `N = 17` enumeration claim still trusts `plantri 5.8` (or requires an independent enumerator / Lean-checked generation step later).
2. **Initial `N16_n14` telemetry history**: The initial `49,661,857`-graph `N16_n14` control ran under an individual `systemd-run` scope prior to adding `run_in_shared_cgroup.sh`'s `memory.peak`/`cpu.stat` JSON telemetry (not re-run to save Stage 0 budget; its output `.pc` was re-verified under the shared slice).
3. **`N = 15` Zenodo certificate replay deferred**: Full `tammes15-certificates.tar.xz` Level 2 + Comparator CI replay (~2.6 core-hours) has not yet been executed locally (`Stage 1` candidate).
4. **`N = 16` unresolved gaps**: Unrefereed status, missing archived search trees (`G5`), 5% + 86-tail MPFR coverage (with 22.2 h tail runtime), manual `n = 13` closure, and `g1filt` inequality divergence remain open in upstream `N = 16`.
5. **Pre-enumeration `N = 17` foundations un-audited / unproved**: `M3`, `M4`, and `M5` remain `DRAFT` awaiting independent audit by OpenAI ChatGPT (GPT-6.2); in particular, `7`-gon exclusion (`7 t_D < 2π`), rattler cap `k_max`, and the `BVCert8` vs. Hashimoto `d = 13` SDP degree gap must be resolved before requesting any large-scale Stage 1 enumeration budget.
