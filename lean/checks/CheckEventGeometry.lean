import math.EventReconstruction
import math.EventTorus
import math.EventOrientation
import math.EventSampling
import math.CoupledSource
import math.RelationalCycles
import math.UntimedPlane
import math.EventSharpRank
import math.EventProtocolStates
import math.EventColumnWave
import math.AxiomScan

/-!
# Verify the axioms used by event geometry and its mathematical dependencies
-/

#print axioms Theory.EventGeometry.Wave.realization_iff
#print axioms Theory.EventGeometry.Wave.Marks.Passes.overlap
#print axioms Theory.EventGeometry.Wave.Exact.result
#print axioms Theory.EventGeometry.no_self_lorentzian
#print axioms Theory.EventGeometry.Gaussian.prob
#print axioms Theory.EventGeometry.Wave.contrast_iff
#print axioms Theory.EventGeometry.Plane.metric_eq
#print axioms Theory.EventGeometry.Plane.curvature_eq
#print axioms Theory.EventGeometry.Plane.reconstruction
#print axioms Theory.EventGeometry.Plane.existence
#print axioms Theory.EventGeometry.Plane.Model.predictions_eq
#print axioms Theory.EventGeometry.nearby_iff
#print axioms Theory.EventGeometry.Patch.mixed
#print axioms Theory.EventGeometry.atlas_iff
#print axioms Theory.EventGeometry.AtlasTest.manifold
#print axioms Theory.EventGeometry.Torus.result
#print axioms Theory.EventGeometry.Wave.Flat.no_arrow
#print axioms Theory.EventGeometry.Gaussian.criterion
#print axioms Theory.EventGeometry.finite_realization
#print axioms Theory.EventGeometry.no_countable_atlas
#print axioms Theory.EventGeometry.Cone.rank_bound
#print axioms Theory.EventGeometry.Cone.Frame.flat
#print axioms Theory.EventGeometry.Holography.Minimal.interior_separation
#print axioms Theory.EventGeometry.Wave.flat_AdS
#print axioms Theory.EventGeometry.Protocol.indistinguishable
#print axioms Theory.EventGeometry.Quadric.trace_tangent
#print axioms Theory.EventGeometry.Quadric.eigen
#print axioms Theory.EventGeometry.Holography.Minimal.measured
#print axioms Theory.EventGeometry.Holography.Minimal.column_eigen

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
