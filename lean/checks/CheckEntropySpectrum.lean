import math.EventEntropySpectrum
import math.AxiomScan

/-!
# Stationary and midpoint jumps for finite quantum memories

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Entropy.SmoothLaw.diagonal
#print axioms Theory.EventGeometry.Entropy.SmoothLaw.slope
#print axioms Theory.EventGeometry.Entropy.SmoothLaw.differential
#print axioms Theory.EventGeometry.Entropy.SmoothLaw.integrate
#print axioms Theory.EventGeometry.Entropy.SmoothLaw.unique
#print axioms Theory.EventGeometry.Entropy.smooth
#print axioms Theory.EventGeometry.Entropy.soft_spectrum
#print axioms Theory.EventGeometry.Entropy.no_integer_continuum
#print axioms Theory.EventGeometry.Entropy.Register.inverse
#print axioms Theory.EventGeometry.Entropy.Register.unit
#print axioms Theory.EventGeometry.Entropy.Register.count
#print axioms Theory.EventGeometry.Entropy.Register.nonempty
#print axioms Theory.EventGeometry.Entropy.Register.grows
#print axioms Theory.EventGeometry.Entropy.Register.entropy
#print axioms Theory.EventGeometry.Entropy.Register.probabilities
#print axioms Theory.EventGeometry.Entropy.Register.taller
#print axioms Theory.EventGeometry.Entropy.Register.root
#print axioms Theory.EventGeometry.Entropy.Register.up
#print axioms Theory.EventGeometry.Entropy.Register.pos
#print axioms Theory.EventGeometry.Entropy.Register.floor
#print axioms Theory.EventGeometry.Entropy.Register.unbounded
#print axioms Theory.EventGeometry.Entropy.Register.fine
#print axioms Theory.EventGeometry.Entropy.Register.digit
#print axioms Theory.EventGeometry.Entropy.Register.positive
#print axioms Theory.EventGeometry.Entropy.Register.fixed
#print axioms Theory.EventGeometry.Entropy.Register.adjacent
#print axioms Theory.EventGeometry.Entropy.Register.determined
#print axioms Theory.EventGeometry.Entropy.Register.interval
#print axioms Theory.EventGeometry.Entropy.Register.area_pos
#print axioms Theory.EventGeometry.Entropy.Register.scale_step
#print axioms Theory.EventGeometry.Entropy.Register.delta
#print axioms Theory.EventGeometry.Entropy.Register.spread
#print axioms Theory.EventGeometry.Entropy.Register.control
#print axioms Theory.EventGeometry.Entropy.Register.constant
#print axioms Theory.EventGeometry.Entropy.Register.ideal_units
#print axioms Theory.EventGeometry.Entropy.Register.characterize
#print axioms Theory.EventGeometry.Entropy.Register.increments
#print axioms Theory.EventGeometry.Entropy.Register.exists_units
#print axioms Theory.EventGeometry.Entropy.Register.between
#print axioms Theory.EventGeometry.Entropy.Register.full
#print axioms Theory.EventGeometry.Entropy.Register.separated
#print axioms Theory.EventGeometry.Entropy.Register.approaches
#print axioms Theory.EventGeometry.Entropy.Register.compatible
#print axioms Theory.EventGeometry.Entropy.Register.display
#print axioms Theory.EventGeometry.Entropy.Register.log_correction
#print axioms Theory.EventGeometry.Entropy.Register.accurate
#print axioms Theory.EventGeometry.Entropy.Register.observable

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    let m := mod.module
    if (`physics).isPrefixOf m || (`problems).isPrefixOf m || (`checks).isPrefixOf m then
      throwError "Unexpected import {m}"
    unless (`math).isPrefixOf m do continue
    modules := modules + 1
    for ci in data.constants do
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      if ci.isAxiom then throwError "Project axiom {ci.name}"
      for a in ← axiomsOf ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
      declarations := declarations + 1
      if ci.isTheorem then proofs := proofs + 1
  logInfo m!"Checked {declarations} declarations including {proofs} proofs in {modules} math modules."
