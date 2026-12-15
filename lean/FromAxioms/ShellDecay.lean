import FromAxioms.ShellMeasure

/-!
# Growth of the invariant shell measures

The inverse energy is bounded by 1/‖p‖ off the origin. This controls the
cone tip in three dimensions. Four powers of decay suffice at infinity.
The frequency convention absorbs the 2π in the Schwartz Fourier transform.
-/

namespace FromAxioms.ShellDecay

open Filter MeasureTheory Wigner ShellMeasure BorelFrames Metric Real
open scoped ENNReal RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)
variable {m : ℝ}

def direction (i : Fin 4) : E := EuclideanSpace.single i (if i = 0 then -1 else 1)

def freq (q : Shell m) : E :=
  WithLp.toLp 2 fun i => (if i = 0 then q.momentum i else -q.momentum i) / (2 * π)

theorem freq_cont : Continuous (freq (m := m)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  have h := (continuous_apply i).comp (@continuous_momentum m)
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact h.div_const _
  · simp only [if_neg hi]
    exact h.neg.div_const _

theorem dual (q : Shell m) (i : Fin 4) :
    -(2 * π) * ⟪freq q, direction i⟫ = q.momentum i := by
  rw [direction, EuclideanSpace.inner_single_right]
  by_cases h : i = 0 <;> simp [freq, h] <;> field_simp

theorem scale (q : Shell m) : q.momentum 0 ≤ 2 * π * ‖freq q‖ := by
  have h := PiLp.norm_apply_le (freq q) 0
  rw [mul_comm (2 * π)]
  simpa [freq, Real.norm_eq_abs, abs_div, abs_of_pos q.energy_pos,
    abs_of_pos pi_pos, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)] using h

theorem spatial_bound (m : ℝ) (v : Spatial) : ‖v‖ ≤ energyOf m v := by
  have hp : 0 ≤ energyOf m v := Real.sqrt_nonneg _
  rw [pi_norm_le_iff_of_nonneg hp]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hp, sq_abs, energyOf_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg m, sq_nonneg (v 0), sq_nonneg (v 1),
    sq_nonneg (v 2)]

def weight (q : Shell m) : ℝ := ((1 + ‖freq q‖) ^ 4)⁻¹

theorem weight_cont : Continuous (weight (m := m)) :=
  ((continuous_const.add freq_cont.norm).pow 4).inv₀ (fun v => by
    change (1 + ‖freq v‖) ^ 4 ≠ (0 : ℝ)
    positivity)

theorem small (m : ℝ) :
    IntegrableOn (fun v : Spatial => (energyOf m v)⁻¹) (ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (by simp [Spatial]) (α := 1) (C := 1)
    (by norm_num [Spatial]) ?_ (energy_cont m).measurable.inv.aestronglyMeasurable
  have h0 : ∀ᵐ v : Spatial ∂volume, v ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h0] with v hv
  have hn := norm_pos_iff.mpr hv
  rw [one_mul, Real.rpow_neg_one, Real.norm_of_nonneg
    (inv_nonneg.mpr (hn.le.trans (spatial_bound m v)))]
  exact inv_anti₀ hn (spatial_bound m v)

theorem tail_bound (v : Spatial) (hv : 1 ≤ ‖v‖) (q : Shell m)
    (he : q.momentum 0 = energyOf m v) :
    (energyOf m v)⁻¹ * weight q ≤ (2 * π) ^ 4 * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
  have hb := spatial_bound m v
  have he' := (he ▸ scale q : energyOf m v ≤ 2 * π * ‖freq q‖)
  have hc : 1 + ‖v‖ ≤ 2 * π * (1 + ‖freq q‖) := by linarith [pi_gt_three]
  have hd : 0 < (1 + ‖freq q‖) ^ 4 := by positivity
  apply (mul_le_of_le_one_left (show 0 ≤ weight q by unfold weight; positivity)
    (inv_le_one_of_one_le₀ (hv.trans hb))).trans
  rw [weight, rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ hd, mul_comm _ ((2 * π) ^ 4), ← mul_pow]
  gcongr

theorem weighted {s : Set Spatial} (hs : MeasurableSet s)
    {P : Spatial → Shell m} (hp : Measurable P)
    (he : ∀ v ∈ s, (P v).momentum 0 = energyOf m v) :
    Integrable weight (measure s P) := by
  rw [ShellMeasure.measure, integrable_map_measure weight_cont.aestronglyMeasurable hp.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (density_measurable m)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hn (v : Spatial) : 0 ≤ energyOf m v := Real.sqrt_nonneg _
  simp only [density, ENNReal.toReal_ofReal (inv_nonneg.mpr (hn _)), smul_eq_mul,
    Function.comp_apply]
  have hm : Measurable (fun v => (energyOf m v)⁻¹ * weight (P v)) :=
    (energy_cont m).measurable.inv.mul (weight_cont.measurable.comp hp)
  have hw (q : Shell m) : 0 ≤ weight q := by unfold weight; positivity
  have hi : IntegrableOn (fun v => (energyOf m v)⁻¹ * weight (P v)) (ball 0 1) := by
    apply (small m).mono' hm.aestronglyMeasurable.restrict
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hn v)) (hw _))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (hn v))
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))
  have ht := (integrable_one_add_norm (μ := volume (α := Spatial)) (r := 4)
    (by norm_num [Spatial])).const_mul ((2 * π) ^ 4)
  have ho : IntegrableOn (fun v => (energyOf m v)⁻¹ * weight (P v)) (s ∩ (ball 0 1)ᶜ) := by
    apply ht.integrableOn.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (hs.inter measurableSet_ball.compl)] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hn v)) (hw _))]
    exact tail_bound v (not_lt.mp (mt mem_ball_zero_iff.mpr hv.2)) _ (he v hv.1)
  exact (hi.union ho).mono_set (fun v hv => or_iff_not_imp_left.mpr fun h => ⟨hv, h⟩)

theorem massive_weight (hm : 0 < m) : Integrable weight (massive hm) :=
  weighted MeasurableSet.univ (shell_cont hm).measurable fun _ _ => rfl

theorem light_weight : Integrable weight light :=
  weighted LightMeasure.measurable light_measurable fun v hv => by
    rw [LightMeasure.coordinates hv]; rfl

theorem compact_finite {μ : Measure (Shell m)} (h : Integrable weight μ) :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hk
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨q, _, hq⟩ := hk.exists_isMinOn ne weight_cont.continuousOn
  exact lt_of_le_of_lt (measure_mono (fun r hr => hq hr))
    (h.measure_ge_lt_top (show 0 < weight q by unfold weight; positivity))

theorem growth {μ : Measure (Shell m)} (h : Integrable weight μ) :
    (μ.map freq).HasTemperateGrowth := by
  refine ⟨4, ?_⟩
  have e (x : E) : (1 + ‖x‖) ^ (-(4 : ℕ) : ℝ) = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp_rw [e]
  rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    freq_cont.measurable.aemeasurable]
  exact h

end
end FromAxioms.ShellDecay
