import physics.NullAreaEntropy
import math.AxiomScan

/-!
# Audit the scalar null energy and stationary focusing bounds

Run `lake lean checks/CheckNullGeodesicFocusing.lean` from the Lean project root. The
named results show which steps the audit covers. The final check visits
every theorem of every imported project module, including private proofs
and generated helpers. Physical conditions remain explicit hypotheses.
-/

#print axioms Theory.LightFront.Region.geometric
#print axioms Theory.LightFront.Region.vacuum_boost
#print axioms Theory.RelativeGraph.regular_of_factors
#print axioms Theory.CutEntropy.paired_energy
#print axioms Theory.ScalarPlane.Split.midpoint
#print axioms Theory.NullStress.flux_formula
#print axioms Theory.NullStress.entropy_restrict
#print axioms Theory.NullStress.evaluated
#print axioms Theory.NullStress.upper_limsup
#print axioms Theory.NullStress.qnec
#print axioms Theory.NullStress.diagonal
#print axioms Theory.NullStress.LinearDomain.charge_identity
#print axioms Theory.NullStress.earlier_of_prepared
#print axioms Theory.NullStress.LinearDomain.local_of_prepared
#print axioms Theory.NullStress.stationary_area
#print axioms Theory.NullStress.area_entropy_upper
#print axioms Theory.NullStress.focusing
#print axioms Theory.NullStress.ground_equality
#print axioms Theory.NullStress.nonvacuum_equality
#print axioms Theory.NullStress.flat_vacuum

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let targets := #[``Theory.NullStress.upper_limsup, ``Theory.NullStress.focusing,
    ``Theory.NullStress.flat_vacuum]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`math).isPrefixOf mod.module || (`physics).isPrefixOf mod.module do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      unless ci.isTheorem && !seen.contains ci.name do continue
      seen := seen.insert ci.name
      count := count + 1
      for a in ← axiomsOf ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
  for target in targets do
    unless seen.contains target do throwError "Missing theorem {target}"
  logInfo m!"Checked {count} project theorems. No unexpected axioms."
