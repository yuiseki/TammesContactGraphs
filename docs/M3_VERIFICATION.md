# Mission M3 Verification: Exact Algebraic Characterization of Danzer's `N = 17` Configuration

This report records the Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) machine verification and independent SymPy/exact-`Fraction` check for approved mission `tammes-17-M3` (mission hash `55f9d3a155b2dbd1d7f8a4e14ba1ed67f3582056f3b6edb03ab67e765f2010a4`, approved by OpenAI ChatGPT GPT-6.2 on 2026-12-07).

Independent numerical cross-check reference: [Tammes best `N = 17` atlas entry](https://wkusner.github.io/atlas/tammes/best-n17/) (matching minimum angle, 34 contact edges, self-stress space dimension 3, symmetry group order 4 `C_{2v}`, and minimum stress coefficient `0.009424`). All numerical references are strictly outside Lean's trust boundary.

## Lean 4 Module Architecture

- [`TammesContactGraphs/Danzer17/Root.lean`](../TammesContactGraphs/Danzer17/Root.lean):
  Defines `P17(u) = 4u^10 - 92u^9 + 24u^8 + 128u^7 - 58u^6 - 78u^5 + 35u^4 + 32u^3 - 4u^2 - 6u - 1` on the single unified closed rational interval `I_D = [157/250, 629/1000]` (`[0.628, 0.629]`), proves `P17Deriv u > 0` across `I_D`, proves `existsUnique_root_P17_in_ID`, defines the unique root `uD`, and derives the tight 12-digit bracket `J_D = [628094415070/10^12, 628094415071/10^12] ⊆ I_D` as a corollary of strict monotonicity on `I_D`.
- [`TammesContactGraphs/Danzer17/Coords.lean`](../TammesContactGraphs/Danzer17/Coords.lean):
  Constructs all 17 `C_{2v}`-aligned points `X_D : Fin 17 → EuclideanSpace ℝ (Fin 3)` explicitly over `ℚ(u_D)` and `sx = √(1 - zC^2)`, `sy = √(1 - zD^2)`, proves strict positivity of all denominators and radicands at `uD` (`radicand_sx_uD_pos`, `radicand_sy_uD_pos`, `zDDen_uD_pos`, `one_add_zC_uD_pos`, `one_add_zD_uD_pos`, `uD_sub_zD_zE_pos`), and derives verified 6-digit outward rational enclosures for all orbit quantities.
- [`TammesContactGraphs/Danzer17/Identities.lean`](../TammesContactGraphs/Danzer17/Identities.lean):
  Reduces all 6 orbit polynomial identities modulo `P17_uD` using exact degree-`≤ 18` quotient certificates, proves `X_D_norm : ∀ i : Fin 17, ‖X_D i‖ = 1`, defines the 34-edge contact graph `danzerContactEdge` (`danzerContactEdge_card : card = 34`), and proves exact contact equality `X_D_contact_eq : danzerContactEdge i j = true → ⟪X_D i, X_D j⟫ = uD`.
- [`TammesContactGraphs/Danzer17/Separation.lean`](../TammesContactGraphs/Danzer17/Separation.lean):
  Sets `deltaNoncontact : ℝ := 1 / 16` (`0.0625`), proves upper bounds `≤ uD - 1/16` across all 35 non-contact `C_{2v}` orbits and dispatches all 102 non-contact pairs (`danzerNoncontactEdge_card : card = 102`, `X_D_noncontact_le`), proves all 136 pairwise inner-product bounds (`X_D_inner_le`), spherical angle separation (`X_D_angle_ge_arccos`), a 14th-order alternating cosine lower bound (`cos_ge_taylor14`), numeric consistency (`arccos_uD_gt_51_09032855_deg`), `danzer17_achievable`, `danzer17_isSeparated_deg`, and the bundled theorem `danzer17_m3_complete`.
- [`TammesContactGraphs/Danzer17.lean`](../TammesContactGraphs/Danzer17.lean) and [`TammesContactGraphs.lean`](../TammesContactGraphs.lean): package exports.
- [`scripts/Axioms.lean`](../scripts/Axioms.lean): `#guard_msgs` axiom check over all 10 headline theorems.

## Verified Headline Theorems & Axiom Audit

Commands executed under `app-tammes17research.slice`:

```bash
./scripts/run_in_shared_cgroup.sh --telemetry-out results/m3_lean_build_telemetry.json -- lake build
./scripts/run_in_shared_cgroup.sh --telemetry-out outputs/raw/m3_axioms_telemetry.json -- lake env lean scripts/Axioms.lean
```

- `lake build`: `Build completed successfully (2602 jobs)`, exit code `0`, `0` errors, `0` warnings.
- `lake env lean scripts/Axioms.lean`: exit code `0`, `0` warnings; every theorem strictly depends only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`):
  1. `TammesContactGraphs.Danzer17.existsUnique_root_P17_in_ID`
  2. `TammesContactGraphs.Danzer17.X_D_norm`
  3. `TammesContactGraphs.Danzer17.X_D_contact_eq`
  4. `TammesContactGraphs.Danzer17.X_D_noncontact_le` (`deltaNoncontact = 1 / 16`)
  5. `TammesContactGraphs.Danzer17.X_D_inner_le`
  6. `TammesContactGraphs.Danzer17.X_D_angle_ge_arccos`
  7. `TammesContactGraphs.Danzer17.arccos_uD_gt_51_09032855_deg`
  8. `TammesContactGraphs.Danzer17.danzer17_achievable`
  9. `TammesContactGraphs.Danzer17.danzer17_isSeparated_deg`
  10. `TammesContactGraphs.Danzer17.danzer17_m3_complete`

## Independent SymPy & Exact-`Fraction` Verification (Outside Lean Trust Boundary)

Command: `./scripts/run_in_shared_cgroup.sh -- python3 scripts/verify_danzer17_algebra.py` (also covered by `tests/test_record_consistency.py`).

- `I_D` derivative monomial lower bound: `8.870824 > 0`.
- `J_D` worst non-contact upper bound (`dot - u_D`): `-0.064254940046 <= -1/16`.
- `P_17`: `deg = 10`, `is_irreducible = True` over `ℚ`.
- All 16 `C_{2v}` orbit equations (`NormA..NormG`, `ContactAB..ContactFG`) reduce to remainder `0` modulo `P_17(u)`.

## Shared-Cgroup Telemetry & Cumulative Stage 0 Budget

All runs were enforced under immutable `app-tammes17research.slice` (`MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`) with the locked cumulative 10 CPU-hour watchdog (`35,400 s` soft stop cap):

| Run | Exit | Wall (s) | Scope CPU (s) | Scope `memory.peak` | OOM | Telemetry artifact |
|---|---:|---:|---:|---:|---|---|
| `lake build` (`2602 jobs`) | 0 | 23.93 | 51.87 | 1,032,257,536 B (~0.96 GiB) | false | [`results/m3_lean_build_telemetry.json`](../results/m3_lean_build_telemetry.json) |
| `lake env lean scripts/Axioms.lean` | 0 | 3.11 | 2.79 | 499,195,904 B (~476 MiB) | false | `outputs/raw/m3_axioms_telemetry.json` (gitignored) |
| `python3 -m unittest discover -s tests -v` (10 tests) | 0 | 4.51 | 3.98 | 64,598,016 B (~62 MiB) | false | [`results/m1_stage0_regression_telemetry.json`](../results/m1_stage0_regression_telemetry.json) |

- Disk usage (`statvfs` + `os.scandir`, no `du`): tracked work directories `2,079,298 B` (`outputs/raw`: `2,053,249 B`, `build`: `16,352 B`, `results`: `9,697 B`); filesystem free `~780.75 GiB` (`838,323,613,696 B`).
- Cumulative Stage 0 CPU consumption across M1 + hardening + M3 (`outputs/raw/stage0_cpu_ledger.json`, including `907.12 s` M1 Stage 0 baseline): **`1,401.99 s` (`0.3894 CPU-hours`) / `10.0 CPU-hours` shared cap** (`budget_exceeded: false`, `oom_detected: false`).

## Independent Audit Note (2026-12-08, OpenAI ChatGPT GPT-6.2)

- **Primary success criteria confirmed**: Audited against commit `7db06b2a8f3648ca4dc3bfd6da4e197da35a3993`. Independent SymPy rational verification confirmed that `P17` has a unique real root `uD` in the unified interval `I_D = [157/250, 629/1000] = [0.628, 0.629]` with positive derivative across `I_D`, and Lean theorem `existsUnique_root_P17_in_ID` verifies this in the Lean 4 kernel.
- **Interval scope clarification (M3 files left frozen)**: In [`TammesContactGraphs/Danzer17/Coords.lean`](../TammesContactGraphs/Danzer17/Coords.lean), positivity of denominators/radicands (`radicand_sx_uD_pos`, `radicand_sy_uD_pos`, `zDDen_uD_pos`, `one_add_zC_uD_pos`, `one_add_zD_uD_pos`, `uD_sub_zD_zE_pos`) and outward rational enclosures (`iv_*`) are proved at the unique root `uD` using the tightened bracket `J_D = [628094415070/10^12, 628094415071/10^12] ⊆ I_D`, rather than uniformly over all points of `I_D`. Over `ℚ`, irreducibility of `P_17` is checked in [`scripts/verify_danzer17_algebra.py`](../scripts/verify_danzer17_algebra.py) outside Lean's kernel.
