import FromAxioms.GraphEndpoints
import FromAxioms.RelativeModularLaw

/-!
# Relative entropy as a spectral logarithm

The distribution is constructed from the graph, including for
nonfaithful states. The logarithm is evaluated on its support.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : Algebra H} {r : Param}

namespace ModularSpectrum

def logValue (z : Space M a x) := Real.log ((1-value z)/value z)

theorem measurable_logValue (M : Algebra H) (a x : H) :
    Measurable (logValue : Space M a x → ℝ) :=
  ((measurable_const.sub (cont_value M a x).measurable).div
    (cont_value M a x).measurable).log

def distribution (M : Algebra H) (a x : H) : Measure ℝ :=
  (law M a x).map logValue

instance finite (M : Algebra H) (a x : H) :
    IsFiniteMeasure (distribution M a x) := by unfold distribution;infer_instance

theorem moment (cyc : Cyclic M a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    Integrable (fun p => Real.exp (-p)) (distribution M a x) := by
  apply (integrable_map_measure (by fun_prop) (measurable_logValue M a x).aemeasurable).mpr
  refine (form_integrable cyc ha hx).congr ?_
  filter_upwards [positive cyc hx,below_one cyc ha hx] with z hz ht
  change value z / (1-value z) = Real.exp (-logValue z)
  rw [Real.exp_neg,logValue,Real.exp_log (div_pos (sub_pos.mpr ht) hz),inv_div]

theorem representation (cyc : Cyclic M a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (r : Param) :
    density M a x r = ∫ p, gap p r ∂distribution M a x := by
  have m : Measurable (fun p => gap p r) := by unfold gap;fun_prop
  rw [distribution,integral_map (measurable_logValue M a x).aemeasurable m.aestronglyMeasurable,
    density,← resolvent]
  have c : (∫ _ : Space M a x, 1/(1+(r:ℝ)) ∂law M a x) = 1/(1+(r:ℝ)) := by
    rw [integral_const,one_mass M a hx,one_smul]
  rw [← c,← integral_sub (integrable_const _) (integrable_kernel M a x r)]
  refine integral_congr_ae ?_
  filter_upwards [positive cyc hx,below_one cyc ha hx] with z hz ht
  rw [gap,logValue,Real.exp_log (div_pos (sub_pos.mpr ht) hz)]
  congr 1
  have hr : 0 < (r:ℝ) := r.property
  have e := denom r (bounds z)
  have d := sub_pos.mpr ht
  rw [kernel,div_eq_div_iff e.ne' (by positivity)]
  field_simp
  ring

theorem logarithm {N : VonNeumannAlgebra H} (cyc : Cyclic N.toStarSubalgebra a)
    (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    (FiniteAt N a x ↔ Integrable (fun p => p) (distribution N.toStarSubalgebra a x)) ∧
    (FiniteAt N a x → relative N a x = ∫ p, p ∂distribution N.toStarSubalgebra a x) := by
  unfold FiniteAt relative
  rw [funext (representation cyc ha hx)]
  have h := gap_moment (moment cyc ha hx)
  exact ⟨⟨h,fun i => (gap_expectation i).1⟩,fun i => (gap_expectation (h i)).2⟩

end ModularSpectrum

end
end FromAxioms.RelativeGraph
