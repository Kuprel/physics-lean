import math.EventSurveyExample
import math.AxiomScan

/-!
# Check the spherical reconstruction, finite predictions and all math imports
-/

#print axioms Theory.EventGeometry.Spherical.Chart.levi
#print axioms Theory.EventGeometry.Spherical.Chart.components
#print axioms Theory.EventGeometry.Spherical.Chart.angular_ricci
#print axioms Theory.EventGeometry.Spherical.Exterior.radial_derivatives
#print axioms Theory.EventGeometry.Spherical.Site.at_equator
#print axioms Theory.EventGeometry.Spherical.Site.geodesic
#print axioms Theory.EventGeometry.Spherical.Site.parallel
#print axioms Theory.EventGeometry.Spherical.Site.boosted
#print axioms Theory.EventGeometry.Spherical.Site.isCurvature
#print axioms Theory.EventGeometry.Spherical.Site.usable
#print axioms Theory.EventGeometry.Spherical.Seen.line
#print axioms Theory.EventGeometry.Spherical.Seen.elapsed_eq
#print axioms Theory.EventGeometry.Spherical.Exterior.optical_maximum
#print axioms Theory.EventGeometry.Spherical.Fits.bracket
#print axioms Theory.EventGeometry.Spherical.Fits.location
#print axioms Theory.EventGeometry.Spherical.Fits.profile
#print axioms Theory.EventGeometry.Spherical.Fits.unique
#print axioms Theory.EventGeometry.Spherical.Exterior.survey
#print axioms Theory.EventGeometry.Spherical.Exterior.moving
#print axioms Theory.EventGeometry.Spherical.Fits.reconstruction
#print axioms Theory.EventGeometry.Spherical.examples
#print axioms Theory.EventGeometry.Spherical.Fits.two
#print axioms Theory.EventGeometry.Spherical.Fits.half_bound
#print axioms Theory.EventGeometry.Spherical.Fits.six
#print axioms Theory.EventGeometry.Spherical.Fits.forecast
#print axioms Theory.EventGeometry.Spherical.realized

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
