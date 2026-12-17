import FromAxioms.NullAreaEntropy

/-!
# Audit the scalar null energy and stationary focusing bounds

Run `lake lean CheckNullGeodesicFocusing.lean` from this directory. The
named results show which steps the audit covers. The final check visits
every theorem of every imported project module, including private proofs
and generated helpers. Physical conditions remain explicit hypotheses.
-/

#print axioms FromAxioms.LightFront.Region.geometric
#print axioms FromAxioms.LightFront.Region.vacuum_boost
#print axioms FromAxioms.RelativeGraph.regular_of_factors
#print axioms FromAxioms.CutEntropy.paired_energy
#print axioms FromAxioms.ScalarPlane.Split.midpoint
#print axioms FromAxioms.NullStress.flux_formula
#print axioms FromAxioms.NullStress.entropy_restrict
#print axioms FromAxioms.NullStress.evaluated
#print axioms FromAxioms.NullStress.upper_limsup
#print axioms FromAxioms.NullStress.qnec
#print axioms FromAxioms.NullStress.diagonal
#print axioms FromAxioms.NullStress.LinearDomain.charge_identity
#print axioms FromAxioms.NullStress.earlier_of_prepared
#print axioms FromAxioms.NullStress.LinearDomain.local_of_prepared
#print axioms FromAxioms.NullStress.stationary_area
#print axioms FromAxioms.NullStress.area_entropy_upper
#print axioms FromAxioms.NullStress.focusing
#print axioms FromAxioms.NullStress.ground_equality
#print axioms FromAxioms.NullStress.nonvacuum_equality
#print axioms FromAxioms.NullStress.flat_vacuum

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := #[``FromAxioms.NullStress.upper_limsup, ``FromAxioms.NullStress.focusing,
    ``FromAxioms.NullStress.flat_vacuum]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`FromAxioms).isPrefixOf mod.module do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      unless ci.isTheorem && !seen.contains ci.name do continue
      seen := seen.insert ci.name
      count := count + 1
      for a in ← collectAxioms ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
  for target in targets do
    unless seen.contains target do throwError "Missing theorem {target}"
  logInfo m!"Checked {count} project theorems. No unexpected axioms."
