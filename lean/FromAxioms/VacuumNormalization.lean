import FromAxioms.VacuumModes

/-!
# The normalization of the massless vacuum in three spatial dimensions

Differentiate the two orderings at equal times **before** removing the
regulator. The resulting contact term converges on spatial test functions,
without spherical symmetry of the test. This fixes the unique coefficient
of the free two-point function for the canonical commutator, in units ℏ = 1.
-/

namespace FromAxioms.VacuumNormalization
noncomputable section
open Filter Topology MeasureTheory Real Set Bornology
abbrev Space := EuclideanSpace ℝ (Fin 3)

private def primitive (x : ℝ) := (arctan x - x / (1 + x^2)) / 2

private theorem slope (x : ℝ) :
    HasDerivAt primitive (x^2 / (1 + x^2)^2) x := by
  have h := ((hasDerivAt_arctan x).sub ((hasDerivAt_id' x).div
    (((hasDerivAt_id' x).pow 2).const_add 1) (by simp; positivity))).div_const 2
  convert h using 1 <;> try rfl
  norm_num
  field_simp
  ring

private theorem endpoint : Tendsto primitive atTop (𝓝 (π / 4)) := by
  have h : Tendsto (fun x : ℝ => x / (1 + x^2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with x hx using by positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
      linarith
  have h' := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub h).div_const 2
  rw [show (π / 2 - 0) / 2 = π / 4 by ring] at h'
  exact h'

theorem radial_mass : (∫ x : ℝ in Ioi 0, x^2 / (1 + x^2)^2) = π / 4 := by
  have h := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => slope x)
    (fun x _ => by positivity) endpoint
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => slope x) h endpoint]
  simp [primitive]

def density (x : Space) := (π^2)⁻¹ * (1 / (1 + ‖x‖^2)^2)

/-- The factor π² is the integral over ordinary three-dimensional volume. -/
theorem mass : (∫ x, density x) = 1 := by
  unfold density
  rw [integral_const_mul, integral_fun_norm_addHaar (volume : Measure Space)
    (fun r : ℝ => 1 / (1 + r^2)^2)]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, Measure.real,
    EuclideanSpace.volume_ball_fin_three, Nat.reduceSub, ← mul_div_assoc, mul_one, radial_mass]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  field_simp

theorem decay : Tendsto (fun x : Space => ‖x‖ ^ Module.finrank ℝ Space * density x)
    (cobounded Space) (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_norm_cobounded_atTop (E := Space))
  have h' := h.const_mul ((π^2)⁻¹)
  rw [mul_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
  · exact Eventually.of_forall (fun x => by unfold density; positivity)
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with x hx
    simp only [Function.comp_apply, density, finrank_euclideanSpace_fin]
    field_simp
    nlinarith [sq_nonneg ‖x‖]


def peak (ε : ℝ) (x : Space) := ε / (π^2 * (‖x‖^2 + ε^2)^2)

theorem point_mass (g : Space → ℂ) (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun ε : ℝ => ∫ x, peak ε x • g x) (𝓝[>] 0) (𝓝 (g 0)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable
    (fun x => by unfold density; positivity) mass decay hg hc
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  simp only [density, peak, finrank_euclideanSpace_fin, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hε]
  field_simp
  ring

/-- The two orderings with arbitrary real coefficient A. -/
def ordered (A ε r t : ℝ) : ℂ :=
  (A : ℂ) / ((r : ℂ)^2 - ((t : ℂ) - ε * Complex.I)^2)

def exchange (A ε r t : ℝ) := ordered A ε r t - ordered A ε r (-t)

theorem at_zero (A ε r : ℝ) : exchange A ε r 0 = 0 := by simp [exchange]

theorem slope_ordered (A r : ℝ) {ε : ℝ} (he : 0 < ε) :
    HasDerivAt (ordered A ε r)
      (-2 * Complex.I * A * ε / ((r : ℂ)^2 + (ε : ℂ)^2)^2) 0 := by
  have hd : (r : ℂ)^2 - ((0 : ℝ) - (ε : ℂ) * Complex.I)^2 =
      (r : ℂ)^2 + (ε : ℂ)^2 := by
    simp [mul_pow, Complex.I_sq]
  have hn : (r : ℂ)^2 + (ε : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show r^2 + ε^2 ≠ 0 by positivity)
  have h := (hasDerivAt_const (0 : ℝ) (A : ℂ)).div
    (((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).sub_const (ε * Complex.I)).pow 2).const_sub
      ((r : ℂ)^2)) (by exact hd ▸ hn)
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply]
  rw [hd]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

theorem equal_time (A : ℝ) {ε : ℝ} (he : 0 < ε) (x : Space) :
    HasDerivAt (exchange A ε ‖x‖)
      ((-4 * Complex.I * (Real.pi : ℂ)^2 * A) * peak ε x) 0 := by
  have h := slope_ordered A ‖x‖ he
  have hn : HasDerivAt (fun t => ordered A ε ‖x‖ (-t))
      ((-1 : ℝ) • (-2 * Complex.I * A * ε / ((‖x‖ : ℂ)^2 + (ε : ℂ)^2)^2)) 0 :=
    HasDerivAt.scomp (h := fun t : ℝ => -t) (g₁ := ordered A ε ‖x‖) 0
      (by simpa using h) (hasDerivAt_id' (0 : ℝ)).neg
  convert h.sub hn using 1 <;> try rfl
  simp only [neg_smul, one_smul, peak]
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring


/-- Differentiate the first time in the commutator. This gives [π,φ],
whose canonical sign is −i. -/
def contact (A : ℝ) (g : Space → ℂ) (ε : ℝ) :=
  ∫ x, deriv (exchange A ε ‖x‖) 0 * g x

theorem contact_limit (A : ℝ) (g : Space → ℂ) (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (contact A g) (𝓝[>] 0)
      (𝓝 ((-4 * Complex.I * (π : ℂ)^2 * A) * g 0)) := by
  refine ((point_mass g hg hc).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [contact, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [(equal_time A (show 0 < ε from he) x).deriv, Complex.real_smul]
  simp only [mul_assoc]

theorem canonical_iff (A : ℝ) (g : Space → ℂ) (hg : Integrable g) (hc : ContinuousAt g 0)
    (hn : g 0 ≠ 0) :
    Tendsto (contact A g) (𝓝[>] 0) (𝓝 (-Complex.I * g 0)) ↔ A = 1 / (4 * π^2) := by
  have h := contact_limit A g hg hc
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  constructor
  · intro h'
    have h₁ := mul_right_cancel₀ hn (tendsto_nhds_unique h h')
    apply Complex.ofReal_injective
    push_cast
    field_simp
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -h₁
  · intro hA
    rw [show -4 * Complex.I * (π : ℂ)^2 * A = -Complex.I by
      rw [hA]; push_cast; field_simp] at h
    exact h

/-- The coefficient selected by the equal-time test agrees with the
normalization of the original integral over positive frequencies. -/
theorem modes_eq {ε : ℝ} (he : 0 < ε) (r t : ℝ) :
    VacuumModes.modes ((t : ℂ) - ε * Complex.I) r =
      ordered (1 / (4 * π^2)) ε r t := by
  rw [(VacuumModes.two_point (z := (t : ℂ) - ε * Complex.I) (by simpa using he) r).2,
    ordered]
  push_cast
  rw [div_div]

theorem canonical_modes (g : Space → ℂ) (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun ε : ℝ => ∫ x : Space,
      deriv (fun t : ℝ => VacuumModes.modes ((t : ℂ) - ε * Complex.I) ‖x‖ -
        VacuumModes.modes (((-t : ℝ) : ℂ) - ε * Complex.I) (-‖x‖)) 0 * g x)
      (𝓝[>] 0) (𝓝 (-Complex.I * g 0)) := by
  have h := contact_limit (1 / (4 * π^2)) g hg hc
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show -4 * Complex.I * (π : ℂ)^2 * ((1 / (4 * π^2) : ℝ) : ℂ) = -Complex.I by
    push_cast; field_simp] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  unfold contact
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  funext t
  rw [exchange, modes_eq hε, modes_eq hε]
  simp only [ordered, Complex.ofReal_neg, neg_sq]

end
end FromAxioms.VacuumNormalization
