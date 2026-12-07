# TammesContactGraphs

Audit, reproduction, and Lean 4 foundations for Tammes contact-graph proofs (`N = 15, 16` audit and `N = 17` research).

Created for `LeanYuisekinLeftToSolve` problem [`tammes-17`](https://github.com/yuiseki/LeanYuisekinLeftToSolve/tree/main/problems/tammes-17).

- **Mission M1 (Stage 0 pilot)**: Audit and reproduce controls for the 2026 computer-assisted proofs of `N = 15` (`mt0-svg/tammes-15`, `doi:10.5281/zenodo.23450670`) and `N = 16` (K. Kępiński, `doi:10.5281/zenodo.23312437`) via `N = 12..14` controls and **independent class/invariant filters** on `plantri` streams (note: independent graph-generator completeness verification is an open audit item, not claimed here).
- **Mission M3 (Danzer `N = 17` exact algebra in Lean 4)**: Kernel-verified exact algebraic characterization of Danzer's 17-point configuration over `ℚ(u_D)` (`P_17` unique root in `I_D = [157/250, 629/1000]`, all 17 unit norms, 34 exact contact edges `⟪X_D i, X_D j⟫ = u_D`, 102 non-contact pairs `≤ u_D - 1/16`, `Achievable 17 (Real.arccos u_D)`, and `51.09032855°` separation), depending strictly on `[propext, Classical.choice, Quot.sound]`. See [`docs/M3_VERIFICATION.md`](docs/M3_VERIFICATION.md).
- **License boundary**: `vendor_upstream/` is gitignored and holds downloaded third-party repositories/archives locally; unlicensed third-party files (such as `Tammes15/Vendor/EM8`) are never copied into this repository.

## Shared Resource Limits & Telemetry

All research workers and child processes run under a single immutable shared systemd user slice (`app-tammes17research.slice`) capped at `MemoryMax=8G`, `MemorySwapMax=0`, and `CPUQuota=400%` via [`scripts/run_in_shared_cgroup.sh`](scripts/run_in_shared_cgroup.sh), which also enforces the shared cumulative 10 CPU-hour Stage 0 watchdog and records `memory.peak`, `cpu.stat`, disk usage (`statvfs` + `os.scandir`), and OOM event counters as JSON.

## Mission M3 (Lean 4 `v4.35.0`) Verification

- Verification report & telemetry: [`docs/M3_VERIFICATION.md`](docs/M3_VERIFICATION.md)
- Lean 4 modules: [`TammesContactGraphs/Danzer17.lean`](TammesContactGraphs/Danzer17.lean) (`Root`, `Coords`, `Identities`, `Separation`)
- Axiom check: [`scripts/Axioms.lean`](scripts/Axioms.lean)
- Independent SymPy / exact-`Fraction` verifier: [`scripts/verify_danzer17_algebra.py`](scripts/verify_danzer17_algebra.py)
- Lean build shared-cgroup telemetry: [`results/m3_lean_build_telemetry.json`](results/m3_lean_build_telemetry.json)

```bash
./scripts/run_in_shared_cgroup.sh --telemetry-out results/m3_lean_build_telemetry.json -- lake build
./scripts/run_in_shared_cgroup.sh -- lake env lean scripts/Axioms.lean
```

## Stage 0 Artifacts & Verification

- Provenance & upstream integrity: [`docs/M1_PROVENANCE.md`](docs/M1_PROVENANCE.md)
- Stage 0 audit verdicts, open audit issues, and control findings: [`docs/M1_STAGE0_AUDIT.md`](docs/M1_STAGE0_AUDIT.md)
- Shared-cgroup runner & telemetry capture: [`scripts/run_in_shared_cgroup.sh`](scripts/run_in_shared_cgroup.sh)
- Streaming `planar_code` independent invariant filter: [`scripts/independent_planar_check.py`](scripts/independent_planar_check.py)
- Control execution script (`--mode all|small`, includes `N16_n14` verification): [`scripts/run_m1_stage0_controls.sh`](scripts/run_m1_stage0_controls.sh)
- Recorded control outputs & checksums: [`results/m1_stage0_controls.json`](results/m1_stage0_controls.json)
- Latest small-regression shared-cgroup telemetry: [`results/m1_stage0_regression_telemetry.json`](results/m1_stage0_regression_telemetry.json)
- Tests (explicitly separated):
  - Record consistency & streaming unit tests: [`tests/test_record_consistency.py`](tests/test_record_consistency.py)
  - Small live computation reproduction & shared-cgroup tests: [`tests/test_small_reproduction.py`](tests/test_small_reproduction.py)

Run all regression tests inside the shared cgroup slice:

```bash
./scripts/run_in_shared_cgroup.sh \
  --telemetry-out results/m1_stage0_regression_telemetry.json \
  -- python3 -m unittest discover -s tests -v
```

## License

Apache License 2.0 (`LICENSE`).
