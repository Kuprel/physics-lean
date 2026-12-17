import FromAxioms.ResolventLog

/-!
# Finiteness of the relative modular log moment

The negative tail of p is controlled by the form norm of the relative
Tomita operator, the integral of exp(-p). The absolute resolvent
difference is then bounded by its signed value and an integrable tail.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy Real MeasureTheory Set Filter Topology

theorem gap_lower (p : ℝ) (r : Param) :
    ‖gap p r‖ ≤ gap p r + 2*exp (-p)*(1+(r:ℝ)^2)⁻¹ := by
  have hr : 0 < (r:ℝ) := r.property
  have e := exp_pos p
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨?_,le_add_of_nonneg_right (by positivity)⟩
  rcases le_total 1 (exp p) with h|h
  · have n : 0 ≤ gap p r := sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left h _))
    exact le_trans (neg_nonpos.mpr (add_nonneg n (by positivity))) n
  have b : exp p * (1+(r:ℝ)^2) ≤ (1+(r:ℝ))*(exp p+r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (r:ℝ))]
  have l : -gap p r ≤ exp (-p)*(1+(r:ℝ)^2)⁻¹ := by
    rw [gap,neg_sub,exp_neg,← mul_inv,← one_div,div_sub_div 1 1 (by positivity) (by positivity)]
    rw [mul_comm (exp p + (r:ℝ)) (1+(r:ℝ))]
    exact le_trans (div_le_div_of_nonneg_right (show 1*(1+(r:ℝ)) - (exp p+r)*1 ≤ 1 by linarith)
      (show 0 ≤ (1+(r:ℝ))*(exp p+r) by positivity)) (one_div_le_one_div_of_le (by positivity) b)
  linarith only [l]

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem gap_moment (e : Integrable (fun p => exp (-p)) ν)
    (i : Integrable (fun r : Param => ∫ p, gap p r ∂ν) spectralMeasure) :
    Integrable (fun p => p) ν := by
  let : SigmaFinite spectralMeasure := by
    apply SigmaFinite.of_map _ (show Measurable (Subtype.val : Param → ℝ) from
      measurable_subtype_coe).aemeasurable
    unfold spectralMeasure
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance
  have u (r : Param) : Integrable (fun p => gap p r) ν := by
    have hr : 0 < (r:ℝ) := r.property
    apply (integrable_const (1/(1+(r:ℝ)))).sub
    refine (integrable_const (1/(r:ℝ))).mono' (show Measurable (fun p => 1/(exp p+r)) by fun_prop).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hr (le_add_of_nonneg_left (exp_pos _).le)
  have m : Measurable (fun z : Param × ℝ => gap z.2 z.1) := by unfold gap; fun_prop
  have all : Integrable (fun z : Param × ℝ => gap z.2 z.1) (spectralMeasure.prod ν) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨.of_forall u,?_⟩
    refine (i.add (integral_bound (∫ p, 2*exp (-p) ∂ν))).mono'
      m.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
    have k := integral_mono (u r).norm
      ((u r).add ((e.const_mul 2).mul_const (1+(r:ℝ)^2)⁻¹)) (fun p => gap_lower p r)
    simp only [Pi.add_apply] at k
    rw [integral_add (u r) ((e.const_mul 2).mul_const _),integral_mul_const] at k
    exact k
  have b := ((integrable_prod_iff' all.aestronglyMeasurable).mp all).2
  exact (integrable_norm_iff continuous_id.aestronglyMeasurable).mp
    (b.congr (.of_forall fun p => (gap_log p).2.2))

end
end FromAxioms.RelativeGraph
