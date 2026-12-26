import math.ThermalDensity

/-! # One-dimensional spectral densities of a point detector -/
namespace Theory.DetectorSpectrum
open MeasureTheory Set Real VacuumModes ThermalDensity
noncomputable section

/-- On the positive light-cone quadrant the fibre of energy ω is an
interval of length ω. This is the density of modes factor in 3+1 dimensions. -/
theorem modes : quadrant.map energy = volume.withDensity ENNReal.ofReal := by
  ext s hs
  let D := {p : ℝ × ℝ | p.2 ∈ s ∧ 0 < p.1 ∧ p.1 < p.2}
  have hd : MeasurableSet D := (measurable_snd hs).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
  have hE : Measurable energy := by unfold energy; fun_prop
  have e : energy ⁻¹' s ∩ (Ioi 0 ×ˢ Ioi 0) =
      (fun z : ℝ × ℝ => (z.1,z.1+z.2)) ⁻¹' D := by
    ext z
    simp [D,energy]
  rw [Measure.map_apply hE hs,quadrant,Measure.prod_restrict,
    Measure.restrict_apply (hE hs),e,
    (measurePreserving_prod_add (volume : Measure ℝ) volume).measure_preimage
      hd.nullMeasurableSet,Measure.prod_apply_symm hd,withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ s
  · have eq : (fun x => (x,w)) ⁻¹' D = Ioo 0 w := by ext; simp [D,hw]
    rw [eq,indicator_of_mem hw,Real.volume_Ioo,sub_zero]
  · simp [D,hw]

/-- Positive argument is excitation. The removable value at zero is
irrelevant to the response of a gapped detector. -/
def thermal (β w : ℝ) := if w = 0 then β⁻¹ else w / (exp (β*w)-1)
def inertial (w : ℝ) := max (-w) 0

variable {β : ℝ} {v : Mode}

theorem positive_frequency (hb : 0 < β) (hv : 0 < energy v) :
    thermal β (energy v) = energy v * density β β v := by
  rw [thermal,ite_eq_right hv.ne',planck hb hv,mul_one_div]

theorem reverse {w : ℝ} (hb : 0 < β) (hw : 0 < w) :
    thermal β (-w) = w + thermal β w := by
  have hp := Real.one_lt_exp_iff.mpr (mul_pos hb hw)
  rw [thermal,thermal,ite_eq_right (neg_ne_zero.mpr hw.ne'),ite_eq_right hw.ne',
    mul_neg,Real.exp_neg]
  rw [show (exp (β*w))⁻¹ - 1 = -(exp (β*w)-1)/exp (β*w) by field_simp; ring]
  rw [div_div_eq_mul_div,neg_mul,neg_div_neg_eq,div_eq_iff (sub_ne_zero.mpr hp.ne'),
    add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hp.ne')]
  ring

theorem negative_frequency (hb : 0 < β) (hv : 0 < energy v) :
    thermal β (-energy v) = energy v * density β 0 v := by
  rw [reverse hb hv,positive_frequency hb hv,jump hb hv,mul_add,mul_one]

theorem thermal_continuousAt (hb : 0 < β) {w : ℝ} (hw : w ≠ 0) :
    ContinuousAt (thermal β) w := by
  have hn : exp (β*w)-1 ≠ 0 := sub_ne_zero.mpr
    (by simpa using (mul_ne_zero hb.ne' hw))
  refine (continuousAt_id.div (by fun_prop : ContinuousAt (fun x => exp (β*x)-1) w) hn).congr ?_
  filter_upwards [eventually_ne_nhds hw] with x hx
  simp [thermal,hx]

theorem measurable (β : ℝ) : Measurable (thermal β) := by
  unfold thermal
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

theorem bounded {w : ℝ} (hb : 0 < β) (hw : 0 < w) : 0 < thermal β w ∧ thermal β w ≤ β⁻¹ := by
  have he : 0 < exp (β*w) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hw))
  rw [thermal,ite_eq_right hw.ne']
  refine ⟨div_pos hw he,?_⟩
  rw [div_le_iff₀ he,← mul_le_mul_iff_right₀ hb,mul_inv_cancel_left₀ hb.ne']
  linarith [Real.add_one_le_exp (β*w)]

theorem growth (hb : 0 < β) (w : ℝ) : ‖thermal β w‖ ≤ β⁻¹ + ‖w‖ := by
  rcases lt_trichotomy 0 w with hw|hw|hw
  · rw [Real.norm_of_nonneg (bounded hb hw).1.le]
    exact (bounded hb hw).2.trans (le_add_of_nonneg_right (norm_nonneg _))
  · subst w
    simp [thermal,abs_of_pos hb]
  · obtain ⟨p,hp,rfl⟩ : ∃ p : ℝ, 0 < p ∧ w = -p :=
      ⟨-w,neg_pos.mpr hw,(neg_neg w).symm⟩
    rw [reverse hb hp,Real.norm_of_nonneg (add_pos hp (bounded hb hp).1).le,
      norm_neg,Real.norm_of_nonneg hp.le,add_comm p]
    exact add_le_add (bounded hb hp).2 le_rfl

end
end Theory.DetectorSpectrum
