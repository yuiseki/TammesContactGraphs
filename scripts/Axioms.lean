import TammesContactGraphs

/-!
# M3 & M4 Axiom Audit

Verifies that every headline theorem in `TammesContactGraphs` depends solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof), with zero `sorryAx` and zero
`Lean.ofReduceBool` / `native_decide`.
-/

open TammesContactGraphs.LocalOpt
open TammesContactGraphs.Danzer17

/-! ## M3 theorems -/

/--
info: 'TammesContactGraphs.Danzer17.existsUnique_root_P17_in_ID' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_root_P17_in_ID

/-- info: 'TammesContactGraphs.Danzer17.X_D_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms X_D_norm

/-- info: 'TammesContactGraphs.Danzer17.X_D_contact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms X_D_contact_eq

/-- info: 'TammesContactGraphs.Danzer17.X_D_noncontact_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms X_D_noncontact_le

/-- info: 'TammesContactGraphs.Danzer17.X_D_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms X_D_inner_le

/-- info: 'TammesContactGraphs.Danzer17.X_D_angle_ge_arccos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms X_D_angle_ge_arccos

/-- info: 'TammesContactGraphs.Danzer17.arccos_uD_gt_51_09032855_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arccos_uD_gt_51_09032855_deg

/-- info: 'TammesContactGraphs.Danzer17.danzer17_achievable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_achievable

/-- info: 'TammesContactGraphs.Danzer17.danzer17_isSeparated_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_isSeparated_deg

/-- info: 'TammesContactGraphs.Danzer17.danzer17_m3_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_m3_complete

/-! ## M4 theorems -/

/-- info: 'TammesContactGraphs.LocalOpt.SO3_minimizer_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SO3_minimizer_mem_slice

/-- info: 'TammesContactGraphs.LocalOpt.residual_soundness_jamming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_soundness_jamming

/-- info: 'TammesContactGraphs.LocalOpt.exact_stress_jamming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_stress_jamming

/-- info: 'TammesContactGraphs.LocalOpt.quantitative_SO3_local_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantitative_SO3_local_isolation

/-- info: 'TammesContactGraphs.LocalOpt.left_inverse_spectral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_inverse_spectral_bound

/-- info: 'TammesContactGraphs.Danzer17.danzer17_spectral_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_spectral_lower_bound

/-- info: 'TammesContactGraphs.Danzer17.danzer17_sameO3Perm_iff_sameSO3Perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_sameO3Perm_iff_sameSO3Perm

/-- info: 'TammesContactGraphs.Danzer17.danzer17_fixed_label_O3_not_SO3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_fixed_label_O3_not_SO3

/-- info: 'TammesContactGraphs.Danzer17.danzer17_SO3_local_optimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_SO3_local_optimality

/-- info: 'TammesContactGraphs.Danzer17.danzer17_O3_local_optimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_O3_local_optimality

/-- info: 'TammesContactGraphs.Danzer17.danzer17_gram_to_O3_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_gram_to_O3_ball

/-- info: 'TammesContactGraphs.Danzer17.danzer17_gram_bridge_local_optimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_gram_bridge_local_optimality

/-- info: 'TammesContactGraphs.Danzer17.danzer17_m4_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_m4_complete
