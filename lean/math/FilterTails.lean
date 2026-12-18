import math.MomentumFilter

/-!
# Local approximation of a spacetime convolution

For a norm-continuous translate of a local observable, the Schwartz
integral exists in operator norm. Cutting it to a ball of radius t/16
costs a rapidly decreasing error, by the absolute moments of the test.
-/
namespace Theory.Ruelle
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : World H) (A : Op H) (f : 𝓢(Event, ℂ))

theorem event_haar : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Velocity))
  infer_instance

attribute [local instance] event_haar

namespace World

def integrand (a : Event) := f a • W.shift a A

def filterOp := ∫ a, W.integrand A f a

def truncate (t : ℝ) := ∫ a in closedBall 0 (t/16), W.integrand A f a

omit [CompleteSpace H] in
theorem integrand_le (a : Event) : ‖W.integrand A f a‖ ≤ ‖f a‖ * ‖A‖ := by
  rw [integrand, norm_smul]
  exact mul_le_mul_of_nonneg_left (W.shift_le a A) (norm_nonneg _)

omit [CompleteSpace H] in
theorem integrable (hc : Continuous (fun a => W.shift a A)) :
    Integrable (W.integrand A f) :=
  (f.integrable.norm.mul_const ‖A‖).mono' (f.continuous.smul hc).aestronglyMeasurable
    (ae_of_all _ (W.integrand_le A f))

theorem smear (hc : Continuous (fun a => W.shift a A)) : W.Smear f A (W.filterOp A f) := by
  intro x y
  let T := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
  change T (∫ a, W.integrand A f a) = _
  rw [← T.integral_comp_comm (W.integrable A f hc)]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  change ⟪y, f a • W.shift a A x⟫_ℂ = _
  rw [inner_smul_right, shift_eval, ← (W.U (-a)).inner_map_map y, cancel]

omit [CompleteSpace H] in
theorem tails (hc : Continuous (fun a => W.shift a A)) :
    Rapid (fun t => W.filterOp A f - W.truncate A f t) := by
  intro n
  let g := fun a => (16:ℝ)^(n+1) * (‖a‖^(n+1) * ‖f a‖) * ‖A‖
  have hi : Integrable g :=
    ((f.integrable_pow_mul volume (n+1)).const_mul ((16:ℝ)^(n+1))).mul_const _
  have hf := W.integrable A f hc
  filter_upwards [eventually_ge_atTop (∫ a, g a), eventually_gt_atTop (0:ℝ)] with t ht ht'
  let s := closedBall (0:Event) (t/16)
  have hs : MeasurableSet s := measurableSet_closedBall
  rw [filterOp, truncate, ← integral_add_compl hs hf, add_sub_cancel_left]
  have bound : t^(n+1) * ‖∫ a in sᶜ, W.integrand A f a‖ ≤ ∫ a, g a := by
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
      0 ≤ t^(n+1))).trans
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral hi (s := sᶜ)
      (ae_of_all _ (fun a => by unfold g; positivity)))
    apply integral_mono_ae ((hf.norm.const_mul _).integrableOn) hi.integrableOn
    apply ae_restrict_of_forall_mem hs.compl
    intro a ha
    have hn : t ≤ 16 * ‖a‖ := by
      have he : t/16 < ‖a‖ := by simpa [s,mem_closedBall] using ha
      linarith
    calc
      t^(n+1) * ‖W.integrand A f a‖ ≤ (16*‖a‖)^(n+1) * (‖f a‖ * ‖A‖) :=
        mul_le_mul (pow_le_pow_left₀ ht'.le hn _) (W.integrand_le A f a)
          (norm_nonneg _) (by positivity)
      _ = g a := by unfold g; ring
  have h := bound.trans ht
  rw [pow_succ', mul_assoc, mul_le_iff_le_one_right ht'] at h
  rw [← one_div]
  exact (le_div_iff₀' (by positivity)).mpr h

end World
end
end Theory.Ruelle
