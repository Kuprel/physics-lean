import math.IdentifiedTests
import physics.FiniteSources
import physics.MeasuredCircuits

namespace Theory
noncomputable section
open Set Filter Topology StateCount ModelOperations QuantumTheory Laboratory
open Reconstruction Axioms LaboratoryCalibration

namespace FiniteTests
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

variable {S : StateCount.System} {R : Operations S.Space}

variable {F : ℕ → System} {T : Tomography F} {L : Labs T} {B : Operations (F 2).Space}

/-- For a chart constructed from the readout, its normalization
and the image of the original states are already determined. -/
theorem measured (m : Measurements F) (same : observed m.D 2 = B)
    (h : Limits (F 2) B) :
    PartOnePremises.AllMeasurements m.reduction.states
      (OrderedLaboratories.measured B m.reduction.chart.coords) ∧
    ExactBitTests m.L m.reduction.chart := by
  subst B
  exact ⟨OrderedLaboratories.all_of_complete _ _ _ h.complete m.reduction.image,
    on_chart m.D rfl h _ m.calibrated⟩
end FiniteTests

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
open Laboratory Reconstruction ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
    (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
    {n : ℕ} (p : Fin n → (O 2).effects)
    (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
    (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
    (model : Reconstructed O 2)
include model

local notation "refBit" => reference O d a1 a7 a8 a3 a9 p a4 a5
local notation "lab" => labs O d a1 a7 a8 a3 a9

/-- Construct the reduced chart from the original bit probabilities.
Every affine probability rule is an actual test in that same chart,
both as a measured pair of coefficients and as a weighted functional. -/
theorem exact_bit_tests :
    Nonempty (refBit).Reduction ∧ ∀ c : (refBit).Reduction,
      PartOnePremises.AllMeasurements c.states (OrderedLaboratories.measured (O 2) c.chart.coords) ∧
      ExactBitTests lab c.chart := by
  refine ⟨(refBit).exists_reduction,?_⟩
  intro c
  let m : Measurements F := ⟨refBit,c⟩
  exact FiniteTests.measured m (congrFun (same O d a1 a7 a8 a3 a9) 2) (test_limit_closure O d a1 2 model)
end FiniteData
end
end Theory
