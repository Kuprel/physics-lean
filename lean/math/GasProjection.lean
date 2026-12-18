import math.GasShell

/-!
# Uniform displacement in one coordinate
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

theorem momentLaw_apply (s : Set Momentum) :
    momentLaw s = volume (shell ∩ s) / ENNReal.ofReal (28*π/3) := by
  rw [momentLaw, Measure.smul_apply, Measure.restrict_apply' shell_measurable, smul_eq_mul,
    shell_volume, inter_comm, mul_comm, div_eq_mul_inv (volume _)]

theorem normalized_strip (u : ℝ) :
    ENNReal.ofReal (14*π*(1-u)/3) / ENNReal.ofReal (28*π/3) =
      ENNReal.ofReal ((1-u)/2) := by
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
  ring

theorem cosine_cdf {u : ℝ} (h : u ∈ Icc (-1:ℝ) 1) :
    momentLaw (cosine ⁻¹' Iic u) = ENNReal.ofReal ((1+u)/2) := by
  rcases le_total u 0 with hu|hu
  · have m := south_volume (u := -u) ⟨neg_nonneg.mpr hu, neg_le.mp h.1⟩
    unfold south at m
    rw [neg_neg] at m
    rw [momentLaw_apply, m, normalized_strip, sub_neg_eq_add]
  have tail : momentLaw (cosine ⁻¹' Ioi u) = ENNReal.ofReal ((1-u)/2) := by
    have E : shell ∩ cosine ⁻¹' Ioi u = north u \ (shell ∩ {p | cosine p = u}) := by
      ext p
      change (_ ∧ u < cosine p) ↔ (_ ∧ u ≤ cosine p) ∧ ¬(_ ∧ cosine p = u)
      exact ⟨fun h => ⟨⟨h.1,h.2.le⟩, fun a => h.2.ne' a.2⟩, fun h =>
        ⟨h.1.1, h.1.2.lt_of_ne (fun a => h.2 ⟨h.1.1,a.symm⟩)⟩⟩
    rw [momentLaw_apply, E, measure_sdiff_null (cosine_fiber u), north_volume ⟨hu,h.2⟩,
      normalized_strip]
  rw [← compl_Ioi, preimage_compl, prob_compl_eq_one_sub (measurableSet_Ioi.preimage measurable_cosine),
    tail, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [h.2])]
  congr 1
  ring

def halfShift (p : Momentum) : ℝ := 1/2 * cosine p

theorem shift_uniform : MeasurePreserving halfShift momentLaw
    (volume.restrict (Ioc (-1/2:ℝ) (-1/2 + 1))) := by
  have hm : Measurable halfShift := measurable_const.mul measurable_cosine
  refine ⟨hm, Measure.ext_of_Iic _ _ ?_⟩
  intro x
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, Real.volume_Ioc, show (-1/2:ℝ) + 1 = 1/2 by norm_num]
  rcases lt_or_ge x (-1/2) with h|h
  · rw [min_eq_right (by linarith : x ≤ 1/2), ENNReal.ofReal_of_nonpos (by linarith)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [in_shell] with p hp
    change ¬1/2 * cosine p ≤ x
    linarith [(abs_le.mp (abs_cosine hp)).1]
  rcases le_total x (1/2) with k|k
  · have e : halfShift ⁻¹' Iic x = cosine ⁻¹' Iic (2*x) := by
      ext p
      change 1/2 * cosine p ≤ x ↔ cosine p ≤ 2*x
      constructor <;> intro <;> linarith
    rw [e, cosine_cdf ⟨by linarith,by linarith⟩, min_eq_right k]
    congr 1
    ring
  · rw [min_eq_left k, show (1/2:ℝ) - -1/2 = 1 by norm_num, ENNReal.ofReal_one,
      ← measure_univ (μ := momentLaw)]
    apply measure_congr
    filter_upwards [in_shell] with p hp
    apply propext
    change 1/2 * cosine p ≤ x ↔ True
    rw [iff_true]
    linarith [(abs_le.mp (abs_cosine hp)).2]

theorem period_uniform :
    MeasurePreserving (fun p => (displacement (1/2) p).1) momentLaw (volume : Measure Circle₁) :=
  (AddCircle.measurePreserving_mk 1 (-1/2)).comp shift_uniform

end
end Theory.TestGas
