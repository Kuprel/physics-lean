import math.EventBlindProfiles

/-!
# A one-sided perturbation with unbounded central derivative

A truncated arctangent produces a prescribed positive derivative
at R. The values and the negative part of the derivative both go
uniformly to zero. This feature survives the finite corrections.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

def ramp (n : ℕ) (t : ℝ) := arctan (scale n*t) / scale n
def steep (n : ℕ) (t : ℝ) := 1 / (1+(scale n*t)^2)

theorem step_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem deriv_ramp (n : ℕ) (t : ℝ) : HasDerivAt (ramp n) (steep n t) t := by
  apply (((hasDerivAt_arctan (scale n*t)).comp (h:=fun r => scale n*r)
    t ((hasDerivAt_id' t).const_mul (scale n))).div_const (scale n)).congr_deriv
  rw [mul_one,mul_div_cancel_right₀ _ (step_pos n).ne']
  rfl

theorem slope_limit (t : ℝ) : |slope t| ≤ 4 := by
  rcases le_total 1 |t| with h|h
  · rw [(edge t h).2,abs_zero]; norm_num
  have v : 0 ≤ cap t := le_max_right _ _
  have q : cap t ≤ 1 := max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
  rw [slope,abs_mul,abs_mul,abs_neg,abs_of_nonneg v,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_of_le_one_right (by positivity) q).trans (mul_le_of_le_one_right (by norm_num) h)

theorem ramp_small (n : ℕ) (t : ℝ) : |ramp n t| ≤ 2 / scale n := by
  rw [ramp,abs_div,abs_of_pos (step_pos n)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (step_pos n).le
  · linarith only [neg_pi_div_two_lt_arctan (scale n*t),pi_lt_four]
  linarith only [arctan_lt_pi_div_two (scale n*t),pi_lt_four]

theorem shrink (A : ℝ) : Tendsto (fun n => A / scale n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

theorem ramp_tends (t : ℝ) : Tendsto (fun n => ramp n t) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => ?_) (shrink 2)
  rw [Real.norm_eq_abs]
  exact ramp_small _ _

theorem steep_tends {t : ℝ} (h : t ≠ 0) :
    Tendsto (fun n => steep n t) atTop (𝓝 0) := by
  have a : Tendsto scale atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n => (scale n*|t|)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (a.atTop_mul_const (abs_pos.mpr h))
  have c : Tendsto (fun n => 1 + (scale n*t)^2) atTop atTop := by
    apply tendsto_atTop_mono _ b
    intro n
    rw [mul_pow,sq_abs,← mul_pow]
    exact le_add_of_nonneg_left zero_le_one
  exact tendsto_const_nhds.div_atTop c

def stepRaw (R : ℝ) (n : ℕ) (r : ℝ) : ℝ × ℝ :=
  (ramp n (r-R)*peak (r-R),
    steep n (r-R)*peak (r-R)+ramp n (r-R)*slope (r-R))

def stepBump (R : ℝ) (n : ℕ) : jets R := by
  refine ⟨stepRaw R n,?_,fun r => ?_,fun r x => ?_⟩
  · unfold stepRaw steep ramp peak slope cap Shell.cut
    have hn := step_pos n
    fun_prop (disch := intros; positivity)
  · apply (((deriv_ramp n (r-R)).mul (peak_deriv (r-R))).comp (h:=fun r => r-R) r
      ((hasDerivAt_id' r).sub_const R)).congr_deriv
    simp only [stepRaw,mul_one]
  have c : 1 ≤ |r-R| := le_of_not_gt fun k => x
    ⟨by linarith only [(abs_lt.mp k).1],by linarith only [(abs_lt.mp k).2]⟩
  simp [stepRaw,(edge _ c).1,(edge _ c).2]

theorem step_center (R : ℝ) (n : ℕ) : (stepBump R n).val R = (0,1) := by
  change stepRaw R n R = _
  norm_num [stepRaw,steep,ramp,peak,cap,Shell.cut]

theorem step_fades (R r : ℝ) (h : r ≠ R) :
    Tendsto (fun n => (stepBump R n).val r) atTop (𝓝 0) := by
  change Tendsto (fun n => stepRaw R n r) atTop (𝓝 ((0:ℝ),0))
  apply Tendsto.prodMk_nhds
  · simpa only [zero_mul] using (ramp_tends (r-R)).mul_const (peak (r-R))
  simpa only [zero_mul,zero_add] using
    ((steep_tends (sub_ne_zero.mpr h)).mul_const (peak (r-R))).add
    ((ramp_tends (r-R)).mul_const (slope (r-R)))

theorem step_bounds (R : ℝ) (n : ℕ) (r : ℝ) :
    |((stepBump R n).val r).1| ≤ 2 / scale n ∧
      -(8 / scale n) ≤ ((stepBump R n).val r).2 := by
  let t := r-R
  change |ramp n t*peak t| ≤ _ ∧ _ ≤ steep n t*peak t + ramp n t*slope t
  have m := height t
  rw [abs_mul,abs_of_nonneg m.1]
  refine ⟨(mul_le_of_le_one_right (abs_nonneg _) m.2).trans (ramp_small _ _),?_⟩
  have q : |ramp n t*slope t| ≤ 8 / scale n := by
    rw [abs_mul]
    exact (mul_le_mul (ramp_small n t) (slope_limit t) (abs_nonneg _) (by
      have := step_pos n; positivity)).trans_eq (by ring)
  exact (abs_le.mp q).1.trans (le_add_of_nonneg_left
    (mul_nonneg (by unfold steep; positivity) m.1))

end
end Theory.EventGeometry.Spherical.Radial.Perturb
