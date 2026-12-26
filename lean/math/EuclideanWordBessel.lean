import Mathlib
import math.Irreducible

/-!
# Character coefficients of the Wilson weight on a circle

One plaquette of compact abelian lattice gauge theory carries the weight
`exp (β (cos θ - 1))`. Its Fourier coefficients `c β m` give the normalized coefficients
`r β m = c β m / c β 0`, which are ratios of modified Bessel functions. For `β ≥ 0` they lie
in `[0,1]`, and `β (1 - r β m) → m²/2` as `β → ∞`. A power of `r β m` proportional to `β`
therefore tends to a Gaussian factor in `m`. The quotients `s β j = r β (j+1) / r β 1` are the
corresponding coefficients for the gauge group SU(2), with limiting exponent `j(j+2)/2`.
-/
namespace Theory.EuclideanWord.Bessel
noncomputable section
set_option autoImplicit false

open Real intervalIntegral Filter Topology
open scoped Nat

/-- The weight of one plaquette, divided by its maximum. -/
def w (β θ : ℝ) : ℝ := exp (β * (cos θ - 1))

/-- Fourier coefficients of the weight. -/
def c (β : ℝ) (m : ℕ) : ℝ := ∫ θ in (-π)..π, w β θ * cos (m * θ)

/-- The normalized coefficients. -/
def r (β : ℝ) (m : ℕ) : ℝ := c β m / c β 0

/-- The normalized coefficients of the gauge group SU(2), indexed by twice the spin. -/
def s (β : ℝ) (j : ℕ) : ℝ := r β (j + 1) / r β 1

theorem w_pos (β θ : ℝ) : 0 < w β θ := exp_pos _

theorem w_cont (β : ℝ) : Continuous (w β) := by
  unfold w; fun_prop

theorem pi_le : -π ≤ π := by linarith [pi_pos]

theorem integrable (β : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ => w β θ * f θ) MeasureTheory.volume (-π) π :=
  ((w_cont β).mul hf).intervalIntegrable _ _

theorem c_zero (β : ℝ) : c β 0 = ∫ θ in (-π)..π, w β θ := by
  simp [c]

theorem c_one (β : ℝ) : c β 1 = ∫ θ in (-π)..π, w β θ * cos θ := by
  simp [c]

theorem c_zero_pos (β : ℝ) : 0 < c β 0 := by
  rw [c_zero]
  exact intervalIntegral_pos_of_pos_on ((w_cont β).intervalIntegrable _ _)
    (fun θ _ => w_pos β θ) (by linarith [pi_pos])

theorem abs_c_le (β : ℝ) (m : ℕ) : |c β m| ≤ c β 0 := by
  rw [c_zero, c]
  refine (abs_integral_le_integral_abs pi_le).trans (integral_mono_on pi_le
    (integrable β (f := fun θ => cos (m * θ)) (by fun_prop)).abs
    ((w_cont β).intervalIntegrable _ _) fun θ _ => ?_)
  rw [abs_mul, abs_of_pos (w_pos β θ)]
  exact mul_le_of_le_one_right (w_pos β θ).le (abs_cos_le_one _)

theorem r_zero (β : ℝ) : r β 0 = 1 := div_self (c_zero_pos β).ne'

theorem abs_r_le (β : ℝ) (m : ℕ) : |r β m| ≤ 1 := by
  rw [r, abs_div, abs_of_pos (c_zero_pos β), div_le_one (c_zero_pos β)]
  exact abs_c_le β m

theorem r_le (β : ℝ) (m : ℕ) : r β m ≤ 1 := (le_abs_self _).trans (abs_r_le β m)

/-! ## Integration by parts against the weight -/

/-- Integration by parts for a function with equal values at `±π`. -/
theorem ibp (β : ℝ) {v v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x) (hc : Continuous v')
    (he : v π = v (-π)) :
    ∫ θ in (-π)..π, w β θ * v' θ = β * ∫ θ in (-π)..π, w β θ * (v θ * sin θ) := by
  have hw : ∀ x, HasDerivAt (w β) (w β x * (β * -sin x)) x := fun x =>
    (((hasDerivAt_cos x).sub_const 1).const_mul β).exp
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (w_cont β).continuousOn hvc.continuousOn
    (fun x _ => hw x) (fun x _ => hv x)
    (((w_cont β).mul (continuous_const.mul continuous_sin.neg)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hwe : w β π = w β (-π) := by simp only [w, cos_neg]
  rw [hwe, he, sub_self, zero_sub, ← integral_const_mul, ← integral_neg]
  congr 1
  ext θ
  ring

theorem sin_moment (β : ℝ) (m : ℕ) :
    ∫ θ in (-π)..π, w β θ * (sin (((m:ℝ) + 1) * θ) * sin θ) = (c β m - c β (m + 2)) / 2 := by
  have e : (fun θ => w β θ * (sin (((m:ℝ) + 1) * θ) * sin θ)) =
      fun θ => (w β θ * cos ((m:ℝ) * θ) - w β θ * cos (((m + 2 : ℕ) : ℝ) * θ)) / 2 := by
    ext θ
    have a1 : cos ((m:ℝ) * θ) = cos (((m:ℝ) + 1) * θ - θ) := by congr 1; ring
    have a2 : cos (((m + 2 : ℕ) : ℝ) * θ) = cos (((m:ℝ) + 1) * θ + θ) := by
      push_cast; congr 1; ring
    rw [a1, a2, cos_sub, cos_add]; ring
  rw [e, integral_div, integral_sub (integrable β (by fun_prop)) (integrable β (by fun_prop))]
  rfl

/-- The recurrence of the modified Bessel functions. -/
theorem rec (β : ℝ) (m : ℕ) :
    2 * (((m:ℝ) + 1) * c β (m + 1)) = β * (c β m - c β (m + 2)) := by
  have h := ibp β (v := fun θ => sin (((m:ℝ) + 1) * θ))
    (v' := fun θ => ((m:ℝ) + 1) * cos (((m:ℝ) + 1) * θ))
    (fun x => by
      have := ((hasDerivAt_id x).const_mul ((m:ℝ) + 1)).sin
      simp only [id, mul_one] at this
      convert this using 1
      ring)
    (by fun_prop)
    (by
      have h := sin_nat_mul_pi (m + 1)
      push_cast at h
      simp only [mul_neg, sin_neg, h, neg_zero])
  have e1 : ∫ θ in (-π)..π, w β θ * (((m:ℝ) + 1) * cos (((m:ℝ) + 1) * θ)) =
      ((m:ℝ) + 1) * c β (m + 1) := by
    rw [c, ← integral_const_mul]
    congr 1; ext θ; push_cast; ring
  rw [e1, sin_moment] at h
  linarith

theorem c_one_eq (β : ℝ) : c β 1 = β * ∫ θ in (-π)..π, w β θ * (sin θ * sin θ) := by
  rw [c_one]
  exact ibp β (fun x => hasDerivAt_sin x) continuous_cos (by rw [sin_neg, sin_pi, neg_zero])

/-! ## Moments of `1 - cos θ` -/

/-- First moment. -/
def A1 (β : ℝ) : ℝ := ∫ θ in (-π)..π, w β θ * (1 - cos θ)
/-- Second moment. -/
def A2 (β : ℝ) : ℝ := ∫ θ in (-π)..π, w β θ * (1 - cos θ) ^ 2
/-- Second moment of the sine. -/
def S (β : ℝ) : ℝ := ∫ θ in (-π)..π, w β θ * (sin θ * sin θ)
/-- A third moment. -/
def B (β : ℝ) : ℝ := ∫ θ in (-π)..π, w β θ * (sin θ * (1 - cos θ) * sin θ)

theorem A1_eq (β : ℝ) : A1 β = c β 0 - c β 1 := by
  rw [c_zero, c_one, ← integral_sub ((w_cont β).intervalIntegrable _ _)
    (integrable β continuous_cos), A1]
  congr 1; ext θ; ring

theorem S_eq (β : ℝ) : S β = 2 * A1 β - A2 β := by
  rw [A1, A2, ← integral_const_mul, ← integral_sub (by
    exact (integrable β (f := fun θ => 1 - cos θ) (by fun_prop)).const_mul 2)
    (integrable β (by fun_prop)), S]
  congr 1; ext θ
  have := sin_sq_add_cos_sq θ
  linear_combination (w β θ) * this

theorem B_eq (β : ℝ) : β * B β = 3 * A1 β - 2 * A2 β := by
  have h := ibp β (v := fun θ => sin θ * (1 - cos θ))
    (v' := fun θ => (1 - cos θ) * (1 + 2 * cos θ))
    (fun x => ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).const_sub 1)).congr_deriv
      (by linear_combination sin_sq_add_cos_sq x))
    (by fun_prop) (by simp)
  rw [B, ← h, A1, A2, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable β (f := fun θ => 1 - cos θ) (by fun_prop)).const_mul 3)
      ((integrable β (f := fun θ => (1 - cos θ) ^ 2) (by fun_prop)).const_mul 2)]
  congr 1; ext θ; ring

theorem A1_nonneg (β : ℝ) : 0 ≤ A1 β :=
  integral_nonneg pi_le fun θ _ => mul_nonneg (w_pos β θ).le (by linarith [cos_le_one θ])

theorem A2_nonneg (β : ℝ) : 0 ≤ A2 β :=
  integral_nonneg pi_le fun θ _ => mul_nonneg (w_pos β θ).le (sq_nonneg _)

theorem w_le_exp {β θ : ℝ} (hβ : 0 ≤ β) (h : cos θ < 0) : w β θ ≤ exp (-β) := by
  unfold w
  rw [exp_le_exp]
  nlinarith

/-- Away from the maximum the weight is exponentially small. -/
theorem A1_le {β : ℝ} (hβ : 0 ≤ β) : A1 β ≤ S β + 4 * π * exp (-β) := by
  have hb : A1 β ≤ ∫ θ in (-π)..π, (w β θ * (sin θ * sin θ) + 2 * exp (-β)) := by
    refine integral_mono_on pi_le (integrable β (by fun_prop))
      ((integrable β (by fun_prop)).add intervalIntegrable_const) fun θ _ => ?_
    have hw := w_pos β θ
    have s2 := sin_sq_add_cos_sq θ
    have h1 := cos_le_one θ
    have h2 := neg_one_le_cos θ
    have he := exp_pos (-β)
    rcases le_or_gt 0 (cos θ) with hc | hc
    · have h3 : 1 - cos θ ≤ sin θ * sin θ := by nlinarith [mul_nonneg hc (sub_nonneg.2 h1)]
      have := mul_le_mul_of_nonneg_left h3 hw.le
      linarith
    · have := w_le_exp hβ hc
      nlinarith
  rw [integral_add (integrable β (by fun_prop)) intervalIntegrable_const, integral_const,
    smul_eq_mul, show (π - -π) * (2 * exp (-β)) = 4 * π * exp (-β) by ring] at hb
  rw [S]; exact hb

theorem A2_le {β : ℝ} (hβ : 0 ≤ β) : A2 β ≤ B β + 8 * π * exp (-β) := by
  have hb : A2 β ≤ ∫ θ in (-π)..π, (w β θ * (sin θ * (1 - cos θ) * sin θ) + 4 * exp (-β)) := by
    refine integral_mono_on pi_le (integrable β (by fun_prop))
      ((integrable β (by fun_prop)).add intervalIntegrable_const) fun θ _ => ?_
    have hw := w_pos β θ
    have s2 := sin_sq_add_cos_sq θ
    have h1 := cos_le_one θ
    have h2 := neg_one_le_cos θ
    have he := exp_pos (-β)
    have e : sin θ * (1 - cos θ) * sin θ = (1 - cos θ) ^ 2 * (1 + cos θ) := by
      linear_combination (1 - cos θ) * s2
    rw [e]
    rcases le_or_gt 0 (cos θ) with hc | hc
    · have : (1 - cos θ) ^ 2 ≤ (1 - cos θ) ^ 2 * (1 + cos θ) :=
        le_mul_of_one_le_right (sq_nonneg _) (by linarith)
      have := mul_le_mul_of_nonneg_left this hw.le
      linarith
    · have := w_le_exp hβ hc
      have hsq : (1 - cos θ) ^ 2 ≤ 4 := by nlinarith
      have h0 : 0 ≤ (1 - cos θ) ^ 2 * (1 + cos θ) := mul_nonneg (sq_nonneg _) (by linarith)
      have := mul_le_mul this hsq (sq_nonneg _) he.le
      have := mul_nonneg hw.le h0
      linarith
  rw [integral_add (integrable β (by fun_prop)) intervalIntegrable_const, integral_const,
    smul_eq_mul, show (π - -π) * (4 * exp (-β)) = 8 * π * exp (-β) by ring] at hb
  rw [B]; exact hb

/-- The weight is at least `exp (-1/2)` on `|θ| ≤ 1/β`. -/
theorem c_zero_ge {β : ℝ} (hβ : 1 ≤ β) : 2 / β * exp (-(1/2)) ≤ c β 0 := by
  have hb : 0 < β := by linarith
  have hi : 1 / β ≤ π := by
    rw [div_le_iff₀ hb]; nlinarith [pi_gt_three]
  rw [c_zero]
  calc 2 / β * exp (-(1/2)) = ∫ θ in (-(1/β))..(1/β), exp (-(1/2)) := by
        rw [integral_const, smul_eq_mul]; ring
    _ ≤ ∫ θ in (-(1/β))..(1/β), w β θ := by
        refine integral_mono_on (by linarith [one_div_pos.mpr hb]) intervalIntegrable_const
          ((w_cont β).intervalIntegrable _ _) fun θ hθ => ?_
        unfold w
        rw [exp_le_exp]
        have hc := one_sub_sq_div_two_le_cos (x := θ)
        have h2 : θ ^ 2 ≤ (1 / β) ^ 2 := sq_le_sq' hθ.1 hθ.2
        have h3 : β * (1 / β) ^ 2 ≤ 1 := by
          rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hb.le,
          mul_nonneg hb.le (by linarith [hc] : (0:ℝ) ≤ cos θ - 1 + θ ^ 2 / 2)]
    _ ≤ ∫ θ in (-π)..π, w β θ :=
        integral_mono_interval (by linarith) (by linarith [one_div_pos.mpr hb]) hi
          (Eventually.of_forall fun θ => (w_pos β θ).le) ((w_cont β).intervalIntegrable _ _)

theorem tail : Tendsto (fun β => β * exp (-β) / c β 0) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (exp (1/2) / 2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with β hβ
    exact div_nonneg (mul_nonneg hβ (exp_pos _).le) (c_zero_pos β).le
  · filter_upwards [eventually_ge_atTop 1] with β hβ
    have hb : 0 < β := by linarith
    have hz := c_zero_ge hβ
    have hp : 0 < 2 / β * exp (-(1/2)) := by positivity
    rw [div_le_iff₀ (c_zero_pos β)]
    calc β * exp (-β) = exp (1/2) / 2 * (β ^ 2 * exp (-β)) * (2 / β * exp (-(1/2))) := by
          rw [show exp (-(1/2)) = (exp (1/2))⁻¹ by rw [exp_neg]]
          field_simp
      _ ≤ exp (1/2) / 2 * (β ^ 2 * exp (-β)) * c β 0 :=
          mul_le_mul_of_nonneg_left hz (by positivity)

theorem tail' : Tendsto (fun β => exp (-β) / c β 0) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail ?_ ?_
  · exact Eventually.of_forall fun β => div_nonneg (exp_pos _).le (c_zero_pos β).le
  · filter_upwards [eventually_ge_atTop 1] with β hβ
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (exp_pos _).le hβ) (c_zero_pos β).le

/-! ## The limits -/

theorem one_sub_r_one (β : ℝ) : 1 - r β 1 = A1 β / c β 0 := by
  rw [r, A1_eq]; field_simp [(c_zero_pos β).ne']

theorem r_one_tendsto : Tendsto (fun β => r β 1) atTop (𝓝 1) := by
  have h : Tendsto (fun β => 1 - r β 1) atTop (𝓝 0) := by
    have u : Tendsto (fun β : ℝ => β⁻¹ + 4 * π * (exp (-β) / c β 0)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.add (tail'.const_mul (4 * π))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · exact Eventually.of_forall fun β => by
        rw [one_sub_r_one]; exact div_nonneg (A1_nonneg β) (c_zero_pos β).le
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      have hz := c_zero_pos β
      rw [one_sub_r_one, div_le_iff₀ hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']
      have h1 := A1_le hβ.le
      have h2 : β * S β = c β 1 := (c_one_eq β).symm
      have h3 : c β 1 ≤ c β 0 := (le_abs_self _).trans (abs_c_le β 1)
      have h4 : S β ≤ β⁻¹ * c β 0 := by
        rw [inv_mul_eq_div, le_div_iff₀ hβ]; linarith
      linarith
  have := h.const_sub 1
  simpa using this

theorem moment_tendsto : Tendsto (fun β => β * A2 β / c β 0) atTop (𝓝 0) := by
  have u : Tendsto (fun β => 3 * (1 - r β 1) + 8 * π * (β * exp (-β) / c β 0)) atTop (𝓝 0) := by
    simpa using ((r_one_tendsto.const_sub 1).const_mul 3).add (tail.const_mul (8 * π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with β hβ
    exact div_nonneg (mul_nonneg hβ (A2_nonneg β)) (c_zero_pos β).le
  · filter_upwards [eventually_ge_atTop 0] with β hβ
    have hz := c_zero_pos β
    rw [one_sub_r_one, div_le_iff₀ hz, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hz.ne',
      div_mul_cancel₀ _ hz.ne']
    have h1 := A2_le hβ
    have h2 := B_eq β
    have h3 := A2_nonneg β
    nlinarith

theorem one_tendsto : Tendsto (fun β => β * (1 - r β 1)) atTop (𝓝 (1/2)) := by
  have u : Tendsto (fun β => (r β 1 + β * A2 β / c β 0) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    (r_one_tendsto.add moment_tendsto).div_const 2
  rw [add_zero] at u
  refine u.congr fun β => ?_
  have h1 : c β 1 = β * S β := c_one_eq β
  have h2 := S_eq β
  rw [A1_eq] at h2
  have key : c β 1 + β * A2 β = 2 * (β * (c β 0 - c β 1)) := by
    rw [h2] at h1; linarith
  rw [one_sub_r_one, A1_eq, r, ← add_div, key]
  ring

theorem rec_r (β : ℝ) (m : ℕ) :
    β * (1 - r β (m + 2)) = β * (1 - r β m) + 2 * ((m:ℝ) + 1) * r β (m + 1) := by
  have h := rec β m
  have hz := c_zero_pos β
  simp only [r]
  field_simp
  linarith

theorem r_tendsto_of {m : ℕ} {L : ℝ} (h : Tendsto (fun β => β * (1 - r β m)) atTop (𝓝 L)) :
    Tendsto (fun β => r β m) atTop (𝓝 1) := by
  have u := (h.mul tendsto_inv_atTop_zero).const_sub 1
  rw [mul_zero, sub_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [mul_assoc, mul_comm (1 - r β m), ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  ring

/-- **The Gaussian exponent.** `β (1 - r β m) → m²/2`. -/
theorem D_tendsto (m : ℕ) : Tendsto (fun β => β * (1 - r β m)) atTop (𝓝 ((m:ℝ) ^ 2 / 2)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [r_zero]
  | one => simpa using one_tendsto
  | more m h0 h1 =>
    have u := h0.add ((r_tendsto_of h1).const_mul (2 * ((m:ℝ) + 1)))
    have e : (m:ℝ) ^ 2 / 2 + 2 * ((m:ℝ) + 1) * 1 = ((m + 2 : ℕ) : ℝ) ^ 2 / 2 := by
      push_cast; ring
    rw [e] at u
    exact u.congr fun β => (rec_r β m).symm

theorem r_tendsto (m : ℕ) : Tendsto (fun β => r β m) atTop (𝓝 1) := r_tendsto_of (D_tendsto m)

/-! ## Powers proportional to `β` -/

/-- If `β (1 - ρ) → L`, then `ρ ^ n → exp (-τ L)` whenever `n / β → τ`. -/
theorem pow_limit {ι : Type*} {l : Filter ι} {β ρ : ι → ℝ} {n : ι → ℕ} {τ L : ℝ}
    (hβ : Tendsto β l atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ))
    (hD : Tendsto (fun k => β k * (1 - ρ k)) l (𝓝 L)) :
    Tendsto (fun k => ρ k ^ n k) l (𝓝 (exp (-(τ * L)))) := by
  have hρ : Tendsto ρ l (𝓝 1) := by
    have u := (hD.mul (tendsto_inv_atTop_zero.comp hβ)).const_sub 1
    rw [mul_zero, sub_zero] at u
    refine u.congr' ?_
    filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with k hk
    simp only [Function.comp]
    rw [mul_assoc, mul_comm (1 - ρ k), ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    ring
  have hpos : ∀ᶠ k in l, 0 < ρ k := hρ.eventually (lt_mem_nhds one_pos)
  have hb : ∀ᶠ k in l, 0 < β k := hβ.eventually (eventually_gt_atTop 0)
  -- `β log ρ → -L` by squeezing between `-β (1 - ρ) / ρ` and `-β (1 - ρ)`
  have hlog : Tendsto (fun k => β k * log (ρ k)) l (𝓝 (-L)) := by
    have lo : Tendsto (fun k => -(β k * (1 - ρ k)) / ρ k) l (𝓝 (-L / 1)) := hD.neg.div hρ one_ne_zero
    rw [div_one] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hD.neg ?_ ?_
    · filter_upwards [hpos, hb] with k hk hbk
      have h := log_le_sub_one_of_pos (inv_pos.mpr hk)
      rw [log_inv] at h
      rw [div_le_iff₀ hk]
      have h2 : ρ k - 1 ≤ log (ρ k) * ρ k := by
        have := mul_le_mul_of_nonneg_right (show 1 - (ρ k)⁻¹ ≤ log (ρ k) by linarith) hk.le
        rwa [sub_mul, one_mul, inv_mul_cancel₀ hk.ne'] at this
      nlinarith [mul_le_mul_of_nonneg_left h2 hbk.le]
    · filter_upwards [hpos, hb] with k hk hbk
      have h := log_le_sub_one_of_pos hk
      nlinarith [mul_le_mul_of_nonneg_left h hbk.le]
  have hprod : Tendsto (fun k => (n k : ℝ) * log (ρ k)) l (𝓝 (-(τ * L))) := by
    have u := hn.mul hlog
    rw [mul_neg] at u
    refine u.congr' ?_
    filter_upwards [hb] with k hk
    rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  refine ((continuous_exp.tendsto _).comp hprod).congr' ?_
  filter_upwards [hpos] with k hk
  simp only [Function.comp]
  rw [exp_natCast_mul, exp_log hk]

/-! ## Positivity -/

/-- Fourier coefficients of powers of the cosine. -/
def a (j : ℕ) (m : ℤ) : ℝ := ∫ θ in (-π)..π, cos θ ^ j * cos (m * θ)

theorem a_zero (m : ℤ) : 0 ≤ a 0 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show a 0 0 = ∫ _ in (-π)..π, (1:ℝ) by simp [a], integral_const, smul_eq_mul, mul_one]
    linarith [pi_pos]
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have : a 0 m = 0 := by
      simp only [a, pow_zero, one_mul]
      rw [integral_comp_mul_left cos hm', integral_cos]
      simp [mul_neg, sin_neg, sin_int_mul_pi]
    rw [this]

theorem a_succ (j : ℕ) (m : ℤ) : a (j + 1) m = (a j (m + 1) + a j (m - 1)) / 2 := by
  have hi : ∀ k : ℤ,
      IntervalIntegrable (fun θ => cos θ ^ j * cos (k * θ)) MeasureTheory.volume (-π) π :=
    fun k => (by fun_prop : Continuous fun θ => cos θ ^ j * cos (k * θ)).intervalIntegrable _ _
  have e : (fun θ => cos θ ^ (j + 1) * cos (m * θ)) =
      fun θ => (cos θ ^ j * cos (((m + 1 : ℤ) : ℝ) * θ) +
        cos θ ^ j * cos (((m - 1 : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h1 : cos (((m + 1 : ℤ) : ℝ) * θ) = cos ((m : ℝ) * θ + θ) := by push_cast; congr 1; ring
    have h2 : cos (((m - 1 : ℤ) : ℝ) * θ) = cos ((m : ℝ) * θ - θ) := by push_cast; congr 1; ring
    rw [h1, h2, cos_add, cos_sub]; ring
  rw [a, e, integral_div, integral_add (hi _) (hi _)]
  rfl

theorem a_nonneg (j : ℕ) : ∀ m, 0 ≤ a j m := by
  induction j with
  | zero => exact a_zero
  | succ j ih =>
    intro m
    rw [a_succ]
    have := ih (m + 1)
    have := ih (m - 1)
    linarith

theorem exp_moment_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℤ) :
    0 ≤ ∫ θ in (-π)..π, exp (β * cos θ) * cos (m * θ) := by
  have hcont : ∀ j : ℕ, Continuous fun θ : ℝ => (β * cos θ) ^ j / (j ! : ℝ) * cos ((m:ℝ) * θ) :=
    fun j => by fun_prop
  have hs : HasSum (fun j : ℕ => ∫ θ in (-π)..π, (β * cos θ) ^ j / j ! * cos (m * θ))
      (∫ θ in (-π)..π, exp (β * cos θ) * cos (m * θ)) := by
    refine hasSum_integral_of_dominated_convergence (fun j _ => β ^ j / j !)
      (fun j => (hcont j).aestronglyMeasurable)
      (fun j => Eventually.of_forall fun θ _ => ?_)
      (Eventually.of_forall fun θ _ => Real.summable_pow_div_factorial β)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ => ?_)
    · rw [norm_mul, norm_div, norm_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ, abs_of_pos (by positivity :
          (0:ℝ) < j !)]
      have h1 := abs_cos_le_one θ
      have h2 := abs_cos_le_one ((m:ℝ) * θ)
      calc (β * |cos θ|) ^ j / j ! * |cos (m * θ)| ≤ β ^ j / j ! * 1 := by
            gcongr
            · exact mul_le_of_le_one_right hβ h1
          _ = β ^ j / j ! := mul_one _
    · have := (NormedSpace.expSeries_div_hasSum_exp (β * cos θ)).mul_right (cos (m * θ))
      rwa [← Real.exp_eq_exp_ℝ] at this
  refine hs.nonneg fun j => ?_
  have e : ∫ θ in (-π)..π, (β * cos θ) ^ j / j ! * cos (m * θ) = β ^ j / j ! * a j m := by
    rw [a, ← integral_const_mul]
    congr 1; ext θ; rw [mul_pow]; ring
  rw [e]
  exact mul_nonneg (by positivity) (a_nonneg j m)

theorem c_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ c β m := by
  have e : c β m = exp (-β) * ∫ θ in (-π)..π, exp (β * cos θ) * cos ((m:ℤ) * θ) := by
    rw [c, ← integral_const_mul]
    congr 1; ext θ
    rw [w, ← mul_assoc, ← exp_add, Int.cast_natCast]
    congr 2; ring
  rw [e]
  exact mul_nonneg (exp_pos _).le (exp_moment_nonneg hβ m)

theorem r_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ r β m :=
  div_nonneg (c_nonneg hβ m) (c_zero_pos β).le

/-! ## The gauge group SU(2) -/

theorem S_pos (β : ℝ) : 0 < S β := by
  have h : 0 < ∫ θ in (0:ℝ)..π, w β θ * (sin θ * sin θ) :=
    intervalIntegral_pos_of_pos_on
      (((w_cont β).mul (by fun_prop : Continuous fun θ => sin θ * sin θ)).intervalIntegrable _ _)
      (fun θ hθ => mul_pos (w_pos β θ) (mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
        (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))) pi_pos
  refine h.trans_le (integral_mono_interval (by linarith [pi_pos]) pi_pos.le le_rfl
    (Eventually.of_forall fun θ => mul_nonneg (w_pos β θ).le (mul_self_nonneg _))
    (integrable β (by fun_prop)))

theorem r_one_pos {β : ℝ} (hβ : 0 < β) : 0 < r β 1 := by
  rw [r, c_one_eq]
  exact div_pos (mul_pos hβ (S_pos β)) (c_zero_pos β)

theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |sin (n * x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    rw [e, sin_add]
    calc |sin (n * x) * cos x + cos (n * x) * sin x|
        ≤ |sin (n * x) * cos x| + |cos (n * x) * sin x| := abs_add_le _ _
      _ ≤ |sin (n * x)| + |sin x| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
            (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      _ ≤ n * |sin x| + |sin x| := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * |sin x| := by push_cast; ring

/-- Each SU(2) character is bounded by its dimension, so the coefficients decrease. -/
theorem c_succ_le {β : ℝ} (hβ : 0 < β) (j : ℕ) : c β (j + 1) ≤ c β 1 := by
  have hm : ∫ θ in (-π)..π, w β θ * (sin (((j:ℝ) + 1) * θ) * sin θ) ≤
      ((j:ℝ) + 1) * S β := by
    rw [S, ← integral_const_mul]
    refine integral_mono_on pi_le (integrable β (by fun_prop))
      ((integrable β (f := fun θ => sin θ * sin θ) (by fun_prop)).const_mul _) fun θ _ => ?_
    have h := abs_sin_nat_mul_le (j + 1) θ
    push_cast at h
    have hw := w_pos β θ
    have : sin (((j:ℝ) + 1) * θ) * sin θ ≤ ((j:ℝ) + 1) * (sin θ * sin θ) := by
      calc sin (((j:ℝ) + 1) * θ) * sin θ ≤ |sin (((j:ℝ) + 1) * θ) * sin θ| := le_abs_self _
        _ = |sin (((j:ℝ) + 1) * θ)| * |sin θ| := abs_mul _ _
        _ ≤ ((j:ℝ) + 1) * |sin θ| * |sin θ| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
        _ = ((j:ℝ) + 1) * (sin θ * sin θ) := by rw [mul_assoc, abs_mul_abs_self]
    nlinarith
  rw [sin_moment] at hm
  have h1 := rec β j
  have h2 : c β 1 = β * S β := c_one_eq β
  have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
  -- `(j+1) c_{j+1} = β (c_j - c_{j+2}) / 2 ≤ β (j+1) S = (j+1) c_1`
  have : ((j:ℝ) + 1) * c β (j + 1) ≤ ((j:ℝ) + 1) * c β 1 := by nlinarith
  exact le_of_mul_le_mul_left this hj

theorem s_zero {β : ℝ} (hβ : 0 < β) : s β 0 = 1 := div_self (r_one_pos hβ).ne'

theorem s_nonneg {β : ℝ} (hβ : 0 < β) (j : ℕ) : 0 ≤ s β j :=
  div_nonneg (r_nonneg hβ.le _) (r_one_pos hβ).le

theorem s_le {β : ℝ} (hβ : 0 < β) (j : ℕ) : s β j ≤ 1 := by
  rw [s, div_le_one (r_one_pos hβ), r, r]
  exact div_le_div_of_nonneg_right (c_succ_le hβ j) (c_zero_pos β).le

theorem s_D_tendsto (j : ℕ) :
    Tendsto (fun β => β * (1 - s β j)) atTop (𝓝 ((j:ℝ) * (j + 2) / 2)) := by
  have u := ((D_tendsto (j + 1)).sub (D_tendsto 1)).div (r_tendsto 1) one_ne_zero
  have e : (((j + 1 : ℕ) : ℝ) ^ 2 / 2 - ((1 : ℕ) : ℝ) ^ 2 / 2) / 1 = (j:ℝ) * (j + 2) / 2 := by
    push_cast; ring
  rw [e] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have h := (r_one_pos hβ).ne'
  show (β * (1 - r β (j + 1)) - β * (1 - r β 1)) / r β 1 = β * (1 - s β j)
  rw [s, div_eq_iff h, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ h]
  ring

/-- **Abelian lattice.** Powers of the coefficients tend to `exp (-τ m²/2)`. -/
theorem u1_limit {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ : Tendsto β l atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (m : ℕ) :
    Tendsto (fun k => r (β k) m ^ n k) l (𝓝 (exp (-(τ * ((m:ℝ) ^ 2 / 2))))) :=
  pow_limit hβ hn ((D_tendsto m).comp hβ)

/-- **SU(2) lattice.** Powers of the coefficients tend to `exp (-τ j(j+2)/2)`. -/
theorem su2_limit {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ : Tendsto β l atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (j : ℕ) :
    Tendsto (fun k => s (β k) j ^ n k) l (𝓝 (exp (-(τ * ((j:ℝ) * (j + 2) / 2))))) :=
  pow_limit hβ hn ((s_D_tendsto j).comp hβ)

end
end Theory.EuclideanWord.Bessel
