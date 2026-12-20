import math.SchrodingerSeries

/-!
# A global Riccati trajectory for a time-dependent squeeze

For any continuous complex pulse, a two-coordinate linear evolution
preserves the indefinite norm. Its quotient therefore stays strictly
inside the unit disk, on the entire real line. A scalar exponential
fixes the vacuum amplitude without a choice of square root.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open SchrodingerMath.Series Complex
open scoped ComplexConjugate InnerProductSpace

def boost (a : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((2 * a) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod ((2 * conj a) • ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem boost_apply (a : ℂ) (p : ℂ × ℂ) :
    boost a p = (2 * a * p.2, 2 * conj a * p.1) := rfl

variable {j : ℝ → ℂ} (a : ℝ)

def pair (j : ℝ → ℂ) (a : ℝ) := solution (fun t => boost (j t)) a (0,1)

def u (j : ℝ → ℂ) (a t : ℝ) := (pair j a t).1
def v (j : ℝ → ℂ) (a t : ℝ) := (pair j a t).2
def disk (j : ℝ → ℂ) (a t : ℝ) := u j a t / v j a t

def factor (d : ℕ) (j : ℝ → ℂ) (a t : ℝ) :=
  exp (∫ s in a..t, -(d:ℂ) * conj (j s) * disk j a s)

variable (hj : Continuous j)
include hj

theorem regular : Regular (fun t => boost (j t)) := by
  intro p
  simp only [boost_apply]
  fun_prop

theorem pair_initial : pair j a a = (0,1) := initial a _ (regular hj)

theorem u_rate (t : ℝ) : HasDerivAt (u j a) (2 * j t * v j a t) t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (rate a _ (regular hj) t)

theorem v_rate (t : ℝ) : HasDerivAt (v j a) (2 * conj (j t) * u j a t) t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (rate a _ (regular hj) t)

theorem conserved (t : ℝ) : ‖v j a t‖^2 - ‖u j a t‖^2 = 1 := by
  have der (s : ℝ) : HasDerivAt (fun x => ‖v j a x‖^2 - ‖u j a x‖^2) 0 s := by
    apply ((v_rate a hj s).norm_sq.sub (u_rate a hj s).norm_sq).congr_deriv
    rw [real_inner_eq_re_inner (𝕜 := ℂ), real_inner_eq_re_inner (𝕜 := ℂ)]
    simp only [RCLike.inner_apply, RCLike.re_to_complex, mul_re, mul_im, conj_re,
      conj_im, re_ofNat, im_ofNat]
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) t a
  simpa [u, v, pair_initial a hj] using h

theorem v_ne (t : ℝ) : v j a t ≠ 0 := by
  intro h
  have e := conserved a hj t
  rw [h, norm_zero] at e
  nlinarith [sq_nonneg ‖u j a t‖]

theorem disk_lt (t : ℝ) : ‖disk j a t‖ < 1 := by
  rw [disk, norm_div, div_lt_one (norm_pos_iff.mpr (v_ne a hj t))]
  nlinarith [conserved a hj t, norm_nonneg (v j a t), norm_nonneg (u j a t)]

theorem disk_rate (t : ℝ) : HasDerivAt (disk j a)
    (2 * (j t - conj (j t) * disk j a t ^ 2)) t := by
  apply ((u_rate a hj t).div (v_rate a hj t) (v_ne a hj t)).congr_deriv
  rw [disk]
  have hv := v_ne a hj t
  field_simp

theorem disk_initial : disk j a a = 0 := by simp [disk, u, v, pair_initial a hj]

theorem factor_rate (d : ℕ) (t : ℝ) :
    HasDerivAt (factor d j a) (-(d:ℂ) * conj (j t) * disk j a t * factor d j a t) t := by
  have hc : Continuous (fun s => -(d:ℂ) * conj (j s) * disk j a s) :=
    (continuous_const.mul hj.star).mul (continuous_iff_continuousAt.mpr fun s =>
      (disk_rate a hj s).continuousAt)
  apply (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).cexp.congr_deriv
  exact mul_comm _ _

omit hj in
theorem factor_initial (d : ℕ) (j : ℝ → ℂ) : factor d j a a = 1 := by simp [factor]

end
end Theory.Squeezing
