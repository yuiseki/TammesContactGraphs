import TammesContactGraphs.GlobalOpt.M8aOptimalityStress

/-!
# M8a Axiom Audit

Verifies that all 7 M8a Track A & B theorems (local optimality equilibrium stress necessity,
Tammes N=17 optimality stress corollary, M6+M8a integrated completeness, Gram-space
equilibrium projection, contact-edge simplification, and exact rational interval-coefficient
Farkas refutation soundness) depend solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof).
-/

open TammesContactGraphs.GlobalOpt

/-- info: 'TammesContactGraphs.GlobalOpt.isLocalOptimalCode_of_isOptimal17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isLocalOptimalCode_of_isOptimal17

/-- info: 'TammesContactGraphs.GlobalOpt.exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal

/-- info: 'TammesContactGraphs.GlobalOpt.isOptimal17_exists_equilibrium_stress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOptimal17_exists_equilibrium_stress

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_m8a_integrated_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_m8a_integrated_completeness

/-- info: 'TammesContactGraphs.GlobalOpt.gram_equilibrium_stress_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram_equilibrium_stress_necessary

/-- info: 'TammesContactGraphs.GlobalOpt.interval_stress_farkas_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interval_stress_farkas_refutes

/-- info: 'TammesContactGraphs.GlobalOpt.interval_stress_lp_signed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interval_stress_lp_signed_sound
