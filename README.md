# TammesContactGraphs

Audit, reproduction, and Lean 4 foundations for Tammes contact-graph proofs (`N = 15, 16` audit and `N = 17` research).

Created for `LeanYuisekinLeftToSolve` problem [`tammes-17`](https://github.com/yuiseki/LeanYuisekinLeftToSolve/tree/main/problems/tammes-17).

- Mission M1 (Stage 0 pilot): audit and reproduce the 2026 computer-assisted proofs for `N = 15` (`mt0-svg/tammes-15`, `doi:10.5281/zenodo.23450670`) and `N = 16` (K. Kępiński, `doi:10.5281/zenodo.23312437`), with `N = 12, 13, 14` Musin–Tarasov / plantri controls and an independent planar-code enumerator check.
- `vendor_upstream/` is gitignored and holds downloaded third-party repositories/archives locally; unlicensed third-party files (such as `Tammes15/Vendor/EM8`) are never copied into this repository.

## Stage 0 Artifacts & Verification

- Provenance & upstream integrity: [`docs/M1_PROVENANCE.md`](docs/M1_PROVENANCE.md)
- Stage 0 audit verdicts & control findings: [`docs/M1_STAGE0_AUDIT.md`](docs/M1_STAGE0_AUDIT.md)
- Control execution script: [`scripts/run_m1_stage0_controls.sh`](scripts/run_m1_stage0_controls.sh)
- Recorded control outputs & checksums: [`results/m1_stage0_controls.json`](results/m1_stage0_controls.json)
- Regression unit tests: [`tests/test_m1_controls.py`](tests/test_m1_controls.py)

Run unit tests under memory and CPU caps:

```bash
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  python3 -m unittest discover -s tests -v
```

## License

Apache License 2.0 (`LICENSE`).
