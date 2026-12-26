import physics.EventCrossingSignal
import math.AxiomScan

/-!
# Recovering the missing density with moving probes

Inspect the principal results by name and check all imported local declarations.
-/

#print axioms Theory.EventGeometry.Crossing.second
#print axioms Theory.EventGeometry.Crossing.displacement
#print axioms Theory.EventGeometry.Crossing.expansion
#print axioms Theory.EventGeometry.Crossing.row_norm
#print axioms Theory.EventGeometry.Crossing.reads
#print axioms Theory.EventGeometry.Crossing.pace
#print axioms Theory.EventGeometry.Crossing.launch
#print axioms Theory.EventGeometry.Crossing.Samples.recover
#print axioms Theory.EventGeometry.Crossing.approaches
#print axioms Theory.EventGeometry.Crossing.Records.limit
#print axioms Theory.EventGeometry.Crossing.Records.recover
#print axioms Theory.EventGeometry.Crossing.possible
#print axioms Theory.EventGeometry.Crossing.Shows.value
#print axioms Theory.EventGeometry.Crossing.realizable
#print axioms Theory.EventGeometry.Crossing.circular
#print axioms Theory.EventGeometry.Crossing.all_times
#print axioms Theory.EventGeometry.Crossing.Tilt.frame
#print axioms Theory.EventGeometry.Crossing.Tilt.channels
#print axioms Theory.EventGeometry.Crossing.Tilt.stress
#print axioms Theory.EventGeometry.Crossing.Tilt.Report.supply
#print axioms Theory.EventGeometry.Crossing.Tilt.Report.Matches.planes
#print axioms Theory.EventGeometry.Crossing.Tilt.Report.Matches.all
#print axioms Theory.EventGeometry.Crossing.Tilt.Report.Matches.source
#print axioms Theory.EventGeometry.Crossing.unit
#print axioms Theory.EventGeometry.Crossing.laws
#print axioms Theory.EventGeometry.Crossing.two
#print axioms Theory.EventGeometry.Crossing.null
#print axioms Theory.EventGeometry.Crossing.energy
#print axioms Theory.EventGeometry.Crossing.density_cont
#print axioms Theory.EventGeometry.Crossing.one
#print axioms Theory.EventGeometry.Crossing.signal
#print axioms Theory.EventGeometry.Crossing.reference
#print axioms Theory.EventGeometry.Crossing.contrast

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
    -- Modules with fixed numerical values live in physics. No physical premise may enter.
    if #[`physics.Axioms, `physics.ExperimentalConditions].contains m ||
        (`problems).isPrefixOf m || (`checks).isPrefixOf m then
      throwError "Unexpected import {m}"
    unless (`math).isPrefixOf m || (`physics).isPrefixOf m do continue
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
  logInfo m!"Checked {declarations} declarations including {proofs} proofs in {modules} project modules."
