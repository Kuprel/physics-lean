import FromAxioms.ChargedScalarField

/-!
# Audit the interacting scalar construction

Run `lake lean CheckChargedScalar.lean` in this directory. The named reports
below cover the main steps. The final check also examines the project
declarations in the imported modules, including private proofs and helpers.
-/

#print axioms FromAxioms.ChargedScalarField.construction
#print axioms FromAxioms.ChargedScalarField.axioms
#print axioms FromAxioms.ChargedScalarField.continuation
#print axioms FromAxioms.SchwingerAxioms.euclidean
#print axioms FromAxioms.SchwingerPositive.complex_positive
#print axioms FromAxioms.SchwingerAxioms.massive
#print axioms FromAxioms.SchwingerDefect.identifies
#print axioms FromAxioms.SchwingerSeparation.noncontact
#print axioms FromAxioms.SchwingerAxioms.construction
#print axioms FromAxioms.SchwingerSpace.graph
#print axioms FromAxioms.SchwingerEnergy.massive
#print axioms FromAxioms.SchwingerClock.time_val
#print axioms FromAxioms.SchwingerSpatial.continuation
#print axioms FromAxioms.SchwingerMixing.spacetime
#print axioms FromAxioms.SchwingerBoxes.separated
#print axioms FromAxioms.SchwingerSignal.nonzero
#print axioms FromAxioms.SchwingerEdge.boundary
#print axioms FromAxioms.SchwingerEdge.detected
#print axioms FromAxioms.SchwingerReconstruction.construction
#print axioms FromAxioms.SchwingerUniqueness.full_support
#print axioms FromAxioms.SchwingerProfiles.analytic
#print axioms FromAxioms.SchwingerWindows.edges
#print axioms FromAxioms.SchwingerDepth.jointly
#print axioms FromAxioms.SchwingerParameters.layer_joint
#print axioms FromAxioms.SchwingerMoving.boundary
#print axioms FromAxioms.SchwingerDetection.region
#print axioms FromAxioms.SchwingerMultitime.euclidean
#print axioms FromAxioms.SchwingerMultitime.unique
#print axioms FromAxioms.SchwingerMultitime.construction
#print axioms FromAxioms.SchwingerRefine.accumulate
#print axioms FromAxioms.SchwingerLocus.centers
#print axioms FromAxioms.SchwingerLocal.narrow
#print axioms FromAxioms.SchwingerLocal.concentration
#print axioms FromAxioms.SchwingerLocal.construction
#print axioms FromAxioms.SchwingerLocal.axis_bound
#print axioms FromAxioms.SliceEquation.variance
#print axioms FromAxioms.SliceField.moment_bound
#print axioms FromAxioms.SliceField.agree
#print axioms FromAxioms.SliceIntegral.integral
#print axioms FromAxioms.SliceApprox.approximate
#print axioms FromAxioms.SliceMotion.invariant
#print axioms FromAxioms.VectorTube.growth
#print axioms FromAxioms.VectorEdge.limit
#print axioms FromAxioms.VectorIntegral.analytic_integral
#print axioms FromAxioms.SliceLift.matrix
#print axioms FromAxioms.SliceInsertion.loss
#print axioms FromAxioms.SliceChain.rapid
#print axioms FromAxioms.SliceTube.growth
#print axioms FromAxioms.SliceSplit.transfer
#print axioms FromAxioms.TimeKernel.parameter
#print axioms FromAxioms.TimeGram.gram
#print axioms FromAxioms.TimeWords.multilinear
#print axioms FromAxioms.SharpBoost.identity
#print axioms FromAxioms.OrderCut.invariant
#print axioms FromAxioms.TimeLocality.locality
#print axioms FromAxioms.TimeRealization.continuous_field
#print axioms FromAxioms.TimeRealization.covariance
#print axioms FromAxioms.TimeRealization.locality
#print axioms FromAxioms.ScalarAxioms.Field.adjoint
#print axioms FromAxioms.ScalarAxioms.Field.closable
#print axioms FromAxioms.ScalarComplex.restrict
#print axioms FromAxioms.ScalarComplex.distribution
#print axioms FromAxioms.ScalarComplex.covariance
#print axioms FromAxioms.ScalarComplex.adjoint
#print axioms FromAxioms.ScalarComplex.closable
#print axioms FromAxioms.ScalarComplex.locality
#print axioms FromAxioms.TimeGenerators.energy
#print axioms FromAxioms.TimeSpectrum.massive
#print axioms FromAxioms.PlaneMomentum.support
#print axioms FromAxioms.PlaneMomentum.characteristic
#print axioms FromAxioms.TimeIdentification.generator
#print axioms FromAxioms.TimeClustering.translation
#print axioms FromAxioms.TimeClustering.cluster
#print axioms FromAxioms.SignalWitness.nonzero
#print axioms FromAxioms.TimeExcitation.interacting
#print axioms FromAxioms.TimeEuclidean.lattice
#print axioms FromAxioms.TimeEuclidean.growing
#print axioms FromAxioms.TimeFullBound.major
#print axioms FromAxioms.TimeAllEuclidean.integral
#print axioms FromAxioms.TimeAllEuclidean.lattice
#print axioms FromAxioms.TimeAllEuclidean.growing
#print axioms FromAxioms.SignalBoundary.represents
#print axioms FromAxioms.SignalBoundary.boundary

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let target := ``FromAxioms.ChargedScalarField.construction
  let some origin ← findModuleOf? target | throwError "Missing construction"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless mod.module == origin || (`FromAxioms).isPrefixOf mod.module do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial || seen.contains ci.name then continue
      seen := seen.insert ci.name
      if ci.isTheorem then count := count + 1
      for a in ← collectAxioms ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
  unless seen.contains target && (env.find? target).any (·.isTheorem) do
    throwError "The construction theorem was not checked"
  logInfo m!"Checked {count} project theorems. No unexpected axioms."
