import physics.ChargedScalarField
import math.AxiomScan

/-!
# Audit the interacting scalar construction

Run `lake lean checks/CheckChargedScalar.lean` from the Lean project root. The named reports
below cover the main steps. The final check also examines the project
declarations in the imported modules, including private proofs and helpers.
-/

#print axioms Theory.ChargedScalarField.construction
#print axioms Theory.ChargedScalarField.axioms
#print axioms Theory.ChargedScalarField.continuation
#print axioms Theory.SchwingerAxioms.euclidean
#print axioms Theory.SchwingerPositive.complex_positive
#print axioms Theory.SchwingerAxioms.massive
#print axioms Theory.SchwingerDefect.identifies
#print axioms Theory.SchwingerSeparation.noncontact
#print axioms Theory.SchwingerAxioms.construction
#print axioms Theory.SchwingerSpace.graph
#print axioms Theory.SchwingerEnergy.massive
#print axioms Theory.SchwingerClock.time_val
#print axioms Theory.SchwingerSpatial.continuation
#print axioms Theory.SchwingerMixing.spacetime
#print axioms Theory.SchwingerBoxes.separated
#print axioms Theory.SchwingerSignal.nonzero
#print axioms Theory.SchwingerEdge.boundary
#print axioms Theory.SchwingerEdge.detected
#print axioms Theory.SchwingerReconstruction.construction
#print axioms Theory.SchwingerUniqueness.full_support
#print axioms Theory.SchwingerProfiles.analytic
#print axioms Theory.SchwingerWindows.edges
#print axioms Theory.SchwingerDepth.jointly
#print axioms Theory.SchwingerParameters.layer_joint
#print axioms Theory.SchwingerMoving.boundary
#print axioms Theory.SchwingerDetection.region
#print axioms Theory.SchwingerMultitime.euclidean
#print axioms Theory.SchwingerMultitime.unique
#print axioms Theory.SchwingerMultitime.construction
#print axioms Theory.SchwingerRefine.accumulate
#print axioms Theory.SchwingerLocus.centers
#print axioms Theory.SchwingerLocal.narrow
#print axioms Theory.SchwingerLocal.concentration
#print axioms Theory.SchwingerLocal.construction
#print axioms Theory.SchwingerLocal.axis_bound
#print axioms Theory.SliceEquation.variance
#print axioms Theory.SliceField.moment_bound
#print axioms Theory.SliceField.agree
#print axioms Theory.SliceIntegral.integral
#print axioms Theory.SliceApprox.approximate
#print axioms Theory.SliceMotion.invariant
#print axioms Theory.VectorTube.growth
#print axioms Theory.VectorEdge.limit
#print axioms Theory.VectorIntegral.analytic_integral
#print axioms Theory.SliceLift.matrix
#print axioms Theory.SliceInsertion.loss
#print axioms Theory.SliceChain.rapid
#print axioms Theory.SliceTube.growth
#print axioms Theory.SliceSplit.transfer
#print axioms Theory.TimeKernel.parameter
#print axioms Theory.TimeGram.gram
#print axioms Theory.TimeWords.multilinear
#print axioms Theory.SharpBoost.identity
#print axioms Theory.OrderCut.invariant
#print axioms Theory.TimeLocality.locality
#print axioms Theory.TimeRealization.continuous_field
#print axioms Theory.TimeRealization.covariance
#print axioms Theory.TimeRealization.locality
#print axioms Theory.ScalarAxioms.Field.adjoint
#print axioms Theory.ScalarAxioms.Field.closable
#print axioms Theory.ScalarComplex.restrict
#print axioms Theory.ScalarComplex.distribution
#print axioms Theory.ScalarComplex.covariance
#print axioms Theory.ScalarComplex.adjoint
#print axioms Theory.ScalarComplex.closable
#print axioms Theory.ScalarComplex.locality
#print axioms Theory.TimeGenerators.energy
#print axioms Theory.TimeSpectrum.massive
#print axioms Theory.PlaneMomentum.support
#print axioms Theory.PlaneMomentum.characteristic
#print axioms Theory.TimeIdentification.generator
#print axioms Theory.TimeClustering.translation
#print axioms Theory.TimeClustering.cluster
#print axioms Theory.SignalWitness.nonzero
#print axioms Theory.TimeExcitation.interacting
#print axioms Theory.TimeEuclidean.lattice
#print axioms Theory.TimeEuclidean.growing
#print axioms Theory.TimeFullBound.major
#print axioms Theory.TimeAllEuclidean.integral
#print axioms Theory.TimeAllEuclidean.lattice
#print axioms Theory.TimeAllEuclidean.growing
#print axioms Theory.SignalBoundary.represents
#print axioms Theory.SignalBoundary.boundary

-- Quartic scalar field. Select a positive coupling from the proved interval. The same field
-- must exhibit locality, the translation gap and a compact fourth-order witness.
section
open Theory WightmanDomain TimeExcitation
set_option autoImplicit false

example : ∃ t : ℝ, 0 < t ∧ ∃ h : SmearFourth.Weak t,
    let B := ScalarTransfer.build h
    ∃ N : TimeRealization.Space B, ∃ U : Motion N PlanePoincare,
      ChargedScalarField.Continuation B N ∧
      (∀ f g, PlaneSeparation.Separated f g → Commute (φ B N f) (φ B N g)) ∧
      ScalarAxioms.SpectrumCondition U.U ∧ ScalarAxioms.Massive (Ω N) U.U ∧
      (∀ f, ScalarAxioms.moment (Ω N) (φ B N) [f] = 0) ∧
      ∃ F : Fin 4 → BulkDistribution.Test, (∀ i, HasCompactSupport ⇑(F i)) ∧
        ScalarAxioms.cumulant (Ω N) (φ B N) F ≠ 0 := by
  obtain ⟨ε, pos, build⟩ := ChargedScalarField.construction
  obtain ⟨h, _, _, _, _, N, U, field, _, cont, _⟩ := build ε ⟨pos, le_rfl⟩
  exact ⟨ε, pos, h, N, U, cont, field.local_commutation, field.spectrum,
    field.massive, field.centered, field.interacting⟩
end

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let target := ``Theory.ChargedScalarField.construction
  let some origin ← findModuleOf? target | throwError "Missing construction"
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless mod.module == origin || (`math).isPrefixOf mod.module || (`physics).isPrefixOf mod.module do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial || seen.contains ci.name then continue
      seen := seen.insert ci.name
      if ci.isTheorem then count := count + 1
      for a in ← axiomsOf ci.name do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Unexpected axiom {a} used by {ci.name}"
  unless seen.contains target && (env.find? target).any (·.isTheorem) do
    throwError "The construction theorem was not checked"
  logInfo m!"Checked {count} project theorems. No unexpected axioms."
