import TammesContactGraphs.Danzer17

/-!
# M3 Axiom Audit

Verifies that every headline theorem in `TammesContactGraphs.Danzer17` depends solely on the
three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero
`Lean.ofReduceBool` / `native_decide`.
-/

open TammesContactGraphs.Danzer17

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
