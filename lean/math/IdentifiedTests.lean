import math.FiniteTests
import math.ObservedLabs
import math.CalibrationTests

namespace Theory
noncomputable section
open Set Filter Topology StateCount ModelOperations QuantumTheory Laboratory
open Reconstruction LaboratoryCalibration

namespace FiniteTests
variable {F : ℕ → System} {T : Tomography F} {L : Labs T} {B : Operations (F 2).Space}

/-- Transfer the original tests to a separately calibrated chart. -/
theorem on_chart (D : Dynamics L) (same : observed D 2 = B)
    (h : Limits (F 2) B)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {K : Set X}
    (C : WeightedChart (F 2) K) (cal : Calibrated T L C) : ExactBitTests L C := by
  subst B
  exact exact_of_available T L C D h.complete cal

end FiniteTests

namespace OrderedLaboratories
section Tests
open BitTestLimits
variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup W] [Module ℝ W]
  (R : Operations W) (C : W →ₗ[ℝ] ℝ × X) (K : Set X)

theorem all_of_complete (full : EffectReadings.Complete R)
    (cal : C '' R.states = (fun v => ((1:ℝ),v)) '' K) :
    PartOnePremises.AllMeasurements K (measured R C) := by
  intro g b valid
  let e : X →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ X b
  refine ⟨homogenize C e,full _ ?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,eq⟩ := cal.subset (mem_image_of_mem C hx)
    rw [evaluate C e eq.symm]
    exact valid v hv
  · intro x hx
    obtain ⟨v,_,eq⟩ := cal.subset (mem_image_of_mem C hx)
    rw [evaluate C e eq.symm,← eq]
    rfl
end Tests
end OrderedLaboratories

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (base : WeightedPreparations O d)

include base in
/-- Limit closure follows as soon as this size is identified. -/
theorem test_limit_closure (N : ℕ) (model : Reconstructed O N) :
    FiniteTests.Limits (F N) (O N) := by
  obtain ⟨C,h⟩ := model
  exact FiniteTests.of_identification (weight O d base N) (base N).2.1 h

variable (prep : JointPreparations O d) (conditionals : PortConditioning O d)
  (joint : JointFrequencies O d) (sep : WeightedTomography O d)
  (model : Reconstructed O 2)
include model

local notation "lab" => labs O d base prep conditionals joint sep

/-- An independently supplied chart can express the laboratory tests
when its unit agrees with the experimental weight. Only the chart
calibration is still needed in this formulation. -/
theorem external_chart_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)
    (cal : Calibrated (tomography O d sep) lab C) : ExactBitTests lab C :=
  FiniteTests.on_chart (devices O d base prep conditionals joint sep)
    (congrFun (same O d base prep conditionals joint sep) 2) (test_limit_closure O d base 2 model) C cal

theorem separate_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (chart : (WeightedReachability.weight C).total = ((lab).tests 2).weight.total) :
    ExactBitTests lab C :=
  external_chart_tests O d base prep conditionals joint sep model C
    (LaboratoryNames.weight_calibration chart)
end FiniteData
end
end Theory
