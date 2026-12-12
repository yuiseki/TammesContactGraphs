# M8a Proof Obligations & Track G Future Gram/SDP Triage

## 1. M8a Proof Obligations Status

| ID | Obligation | Formal / Verified Artifact | Status |
|---|---|---|---|
| PO-M8a-1 | Necessary optimality condition: every locally optimal spherical code at $u \in [0, 1)$ admits a normalized nonnegative equilibrium stress on its true contact graph $E(p, u)$ | `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` (`exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal`, `isOptimal17_exists_equilibrium_stress`) | **PROVED** (standard axioms only; audited in `scripts/AxiomsM8a.lean`) |
| PO-M8a-2 | M6 + M8a integrated completeness without modifying M6 trusted statements | `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` (`tammes17_m8a_integrated_completeness`) | **PROVED** (`M6TrustedStatements.lean` SHA-256 unchanged) |
| PO-M8a-3 | Gram-space projection of equilibrium stress equations & exact contact-edge simplification | `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` (`gram_equilibrium_stress_necessary`, `gramStressCoeff_of_contact`) | **PROVED** |
| PO-M8a-4 | Exact rational Farkas dual soundness for interval-enclosed Gram stress LP (signed rows) | `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` (`interval_stress_farkas_refutes`, `interval_stress_lp_signed_sound`) | **PROVED** |
| PO-M8a-5 | 128-bit MPFR Gram contraction (incl. cyclic 2-sector `miv_cos_0_2pi`) + exact GMP `mpq_t` Farkas stress verification (`m2-strict-mpfr-v5.0`) + 100% `m2-v4.0` backward compatibility | `scripts/verify_m2_strict_mpfr.c`, `scripts/verify_m8a_full_certificates.py` | **VERIFIED** (100% pass rate on all pilot certs & legacy `m2-v4.0` fixtures) |
| PO-M8a-6 | Semantic separation of `optimality_infeasible`, `geometrically_infeasible`, and `boundary_no_strict_improvement` | `scripts/m8a_stress_solver.c`, `scripts/verify_m2_strict_mpfr.c`, `tests/test_m8a_stress_refutation.py` | **VERIFIED** (10/10 adversarial mutations rejected; 5/5 positive controls incl. zero-stress-edge square pyramid preserved) |
| PO-M8a-7 | CI reproducibility (Lean hygiene + axiom audit script registration + C/MPFR build + regression tests + Stage 0 ledger) | `scripts/verify_lean_ci.sh`, `.github/workflows/c-mpfr-regression.yml`, `tests/fixtures/m8a_regression_fixtures.json`, `results/stage0_cpu_ledger.json` | **VERIFIED** |

## 2. Track G — Future Gram / SDP Triage (Post-M8a Recommendations)

Based on M8a's empirical findings on M7c-unresolved $n=17$ graphs:

1. **Why Dynamic Stress LP Works (and Where It Saturates)**:
   - Root-only stress LP (`A1`) closes almost nothing beyond M7c because the root interval Gram matrix $G$ is still too wide on non-adjacent 2-hop/3-hop pairs.
   - Once BnB fixes 3–6 vertices and M7c's Gram contraction + cyclic 2-sector sum narrows $G_{jk}$, the dynamic stress LP (`TNODE_STRESS_LP_LEAF`) refutes sub-boxes that are geometrically still feasible, cutting BnB nodes and raising verified closures on M7c-unresolved $n=17$ graphs by **+45% to +79%** over matched-budget M7c.
   - However, graphs with higher edge counts ($E \ge 31$) or flexible 5-gon/6-gon regions still leave wide intervals in $G$, where linear stress rows alone cannot certify infeasibility without deeper branching.
2. **Recommended Next Research Direction (M8b — Lightweight Certified Gram PSD + Stress Coupling, NOT Generic SDP)**:
   - **High priority**: Add cheap **3×3 / 4×4 principal minor PSD cuts** and **second-order optimality / strict-stress-free vertex pruning** (e.g. checking whether an unshiftable vertex's star can even support a nonnegative equilibrium cone) directly inside the BnB node before invoking heavy SDP.
   - **Medium priority**: Optimize `verify_m2_strict_mpfr.c` verification throughput (Track H shows `S3_optimality_tree_3d_ia` trees are currently verified at ~1.2 s/cert in 128-bit MPFR because `contract_gram_mpfr` is recomputed at every stress leaf; caching the MPFR Gram matrix across parent->child nodes or only verifying `contract_gram_mpfr` on active 2-hop pairs will cut verification time by >5×).
   - **Defer**: A full generic rational SDP solver for $17 \times 17$ Gram matrices is **not** recommended until cheap local PSD + stress-cone cuts saturate; the per-node cost of generic SDP is orders of magnitude higher than M8a's sub-millisecond Phase-I Farkas LP.
