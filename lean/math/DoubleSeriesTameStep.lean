import math.DoubleSeriesTame

/-!
# Convergence of tame series and the induction step in `t`

`Tame K ρ₀ B M U` bounds the coefficients of `tᵐ`, `m ≤ M`, of the formal series
`U = ∑ uₘₙ tᵐ yⁿ`. This file proves the two ends of a convergence proof by induction on the
power of `t`.

* The end: `Tame.coeff_le` gives `|uₘₙ| ≤ B (K/(ρ₀-ρ))ᵐ (1/ρ)ⁿ`, and if `U` is tame for every
  cutoff then it converges on the box `|t| < (ρ₀-ρ)/K`, `|y| < ρ`, for each `0 < ρ < ρ₀`
  (`converges_of_tame`).
* The step: suppose the coefficient of `tᴹ⁺¹` in `U` is `1/(M+1)` times the coefficient of `tᴹ`
  in `W`, as it is when `∂ₜU = W`. If at order `M`

    `nrm ρ M W ≤ c Kᴹ / ((M+1)² (ρ₀-ρ)ᴹ) + c' Kᴹ / ((M+1) (ρ₀-ρ)ᴹ⁺¹)`

  and `4 c ρ₀ + 4 c' ≤ B K`, then `U` satisfies the tame bound with the constant `B` at order
  `M + 1` (`nrm_succ_le`). `Tame.step` and `Tame.step_of_dt` package this: from
  `Tame K ρ₀ B M U`, `DTame K ρ₀ C M W` and `4 C ≤ B K` they give `Tame K ρ₀ B (M + 1) U`.

The point of the step is that `B` does not change, so the induction closes once `K` is large.
Nothing here constructs a solution of an equation: the series `U` and `W` are given.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

section
variable {K ρ₀ B : ℝ} {M : ℕ} {U : Formal}

/-! ## Coefficient bounds and convergence -/

/-- The coefficients of a tame series: `|uₘₙ| ≤ B (K/(ρ₀-ρ))ᵐ (1/ρ)ⁿ` for `m ≤ M`. -/
theorem Tame.coeff_le (h : Tame K ρ₀ B M U) {m : ℕ} (hm : m ≤ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < ρ₀) (n : ℕ) :
    |coeff₂ U m n| ≤ B * (K / (ρ₀ - ρ)) ^ m * (1 / ρ) ^ n := by
  have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
  have hw := tameWeight_nonneg h.K_pos.le hd m
  have h1 : ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n) ≤
      ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) m) :=
    (ofReal_coeff_le_nrm ρ m n U).trans (h.bound m hm ρ hρ hρ')
  have h2 : |coeff₂ U m n| * ρ ^ n ≤ B * tameWeight K (ρ₀ - ρ) m :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.B_nonneg hw)).mp h1
  have h3 : B * tameWeight K (ρ₀ - ρ) m ≤ B * (K / (ρ₀ - ρ)) ^ m :=
    mul_le_mul_of_nonneg_left (tameWeight_le_pow h.K_pos.le hd m) h.B_nonneg
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hρn]
  exact h2.trans h3

/-- A series that is tame for every cutoff converges on the box `|t| < (ρ₀-ρ)/K`, `|y| < ρ`,
for each `0 < ρ < ρ₀`. On every smaller box its terms are bounded by `B`. -/
theorem converges_of_tame (h : ∀ M, Tame K ρ₀ B M U) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ₀) :
    Converges U ((ρ₀ - ρ) / K) ρ := by
  intro τ' r' hτ' hτ'' hr' hr''
  have hK := (h 0).K_pos
  have hB := (h 0).B_nonneg
  have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
  have h2 : K / (ρ₀ - ρ) * τ' ≤ 1 := by
    rw [lt_div_iff₀ hK] at hτ''
    rw [div_mul_eq_mul_div, div_le_one₀ hd]
    linarith
  have h3 : 1 / ρ * r' ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one₀ hρ]
    exact hr''.le
  have h4 : 0 ≤ K / (ρ₀ - ρ) * τ' := mul_nonneg (div_nonneg hK.le hd.le) hτ'
  have h5 : 0 ≤ 1 / ρ * r' := mul_nonneg (one_div_nonneg.mpr hρ.le) hr'
  refine ⟨B, fun m n => ?_⟩
  have h1 := (h m).coeff_le le_rfl hρ hρ' n
  calc |coeff₂ U m n| * τ' ^ m * r' ^ n
      ≤ B * (K / (ρ₀ - ρ)) ^ m * (1 / ρ) ^ n * τ' ^ m * r' ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hτ' m))
          (pow_nonneg hr' n)
    _ = B * ((K / (ρ₀ - ρ) * τ') ^ m * (1 / ρ * r') ^ n) := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ B * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_one₀ h4 h2) (pow_le_one₀ h5 h3) (pow_nonneg h5 n) zero_le_one) hB
    _ = B := by rw [mul_one, mul_one]

end

/-! ## The induction step -/

/-- One step of the induction on the power of `t`. Let the coefficient of `tᴹ⁺¹` in `U` be
`1/(M+1)` times the coefficient of `tᴹ` in `W`. If the norm of `W` at order `M` is at most `c`
tame weights plus `c'` loss weights, and `4 c ρ₀ + 4 c' ≤ B K`, then `U` satisfies the tame bound
with the constant `B` at order `M + 1`. -/
theorem nrm_succ_le {K ρ₀ B c c' ρ : ℝ} {M : ℕ} {U W : Formal} (hK : 0 < K) (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (hBK : 4 * c * ρ₀ + 4 * c' ≤ B * K) (hρ : 0 < ρ) (hρ' : ρ < ρ₀)
    (hUW : ∀ n, coeff₂ U (M + 1) n = coeff₂ W M n / ((M : ℝ) + 1))
    (hW : nrm ρ M W ≤ ENNReal.ofReal
      (c * tameWeight K (ρ₀ - ρ) M + c' * lossWeight K (ρ₀ - ρ) M)) :
    nrm ρ (M + 1) U ≤ ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) (M + 1)) := by
  have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
  have hρ₀ : 0 < ρ₀ := hρ.trans hρ'
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hM' : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  have h1 : nrm ρ (M + 1) U ≤ ENNReal.ofReal (1 / ((M : ℝ) + 1)) * nrm ρ M W := by
    refine nrm_le_mul_of_forall hM' fun n => ?_
    rw [hUW n, abs_div, abs_of_pos hM]
    exact le_of_eq (by ring)
  have h2 : c * tameWeight K (ρ₀ - ρ) M + c' * lossWeight K (ρ₀ - ρ) M ≤
      (c * ρ₀ + c') * lossWeight K (ρ₀ - ρ) M := by
    have h3 := tameWeight_le_lossWeight hK.le hd (by linarith : ρ₀ - ρ ≤ ρ₀) M
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    linarith
  have hC : 0 ≤ c * ρ₀ + c' := add_nonneg (mul_nonneg hc hρ₀.le) hc'
  have h5 := lossWeight_div_le_tameWeight (B := B) hK.le hd hC (by linarith) M
  calc nrm ρ (M + 1) U
      ≤ ENNReal.ofReal (1 / ((M : ℝ) + 1)) * nrm ρ M W := h1
    _ ≤ ENNReal.ofReal (1 / ((M : ℝ) + 1)) * ENNReal.ofReal
          (c * tameWeight K (ρ₀ - ρ) M + c' * lossWeight K (ρ₀ - ρ) M) :=
        mul_le_mul' le_rfl hW
    _ = ENNReal.ofReal (1 / ((M : ℝ) + 1) *
          (c * tameWeight K (ρ₀ - ρ) M + c' * lossWeight K (ρ₀ - ρ) M)) :=
        (ENNReal.ofReal_mul hM').symm
    _ ≤ ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) (M + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 1 / ((M : ℝ) + 1) *
              (c * tameWeight K (ρ₀ - ρ) M + c' * lossWeight K (ρ₀ - ρ) M)
            ≤ 1 / ((M : ℝ) + 1) * ((c * ρ₀ + c') * lossWeight K (ρ₀ - ρ) M) :=
              mul_le_mul_of_nonneg_left h2 hM'
          _ = (c * ρ₀ + c') * lossWeight K (ρ₀ - ρ) M / ((M : ℝ) + 1) := by ring
          _ ≤ B * tameWeight K (ρ₀ - ρ) (M + 1) := h5

section
variable {K ρ₀ B C : ℝ} {M : ℕ} {U W : Formal}

/-- The induction step for tame series. If `U` is tame up to order `M` with the constant `B`,
the coefficient of `tᴹ⁺¹` in `U` is `1/(M+1)` times the coefficient of `tᴹ` in `W`, `W` is tame
after the loss of one derivative up to order `M` with the constant `C`, and `4 C ≤ B K`, then
`U` is tame up to order `M + 1` with the same constant `B`. -/
theorem Tame.step (hU : Tame K ρ₀ B M U) (hW : DTame K ρ₀ C M W) (hBK : 4 * C ≤ B * K)
    (hUW : ∀ n, coeff₂ U (M + 1) n = coeff₂ W M n / ((M : ℝ) + 1)) :
    Tame K ρ₀ B (M + 1) U :=
  hU.succ fun ρ hρ hρ' =>
    nrm_succ_le (c := 0) (c' := C) hU.K_pos le_rfl hW.B_nonneg (by linarith) hρ hρ' hUW
      (by
        rw [zero_mul, zero_add]
        exact hW.bound M le_rfl ρ hρ hρ')

/-- The induction step when `W` is the derivative of `U` in `t`. -/
theorem Tame.step_of_dt (hU : Tame K ρ₀ B M U) (hW : DTame K ρ₀ C M (dt U))
    (hBK : 4 * C ≤ B * K) : Tame K ρ₀ B (M + 1) U :=
  hU.step hW hBK fun _ => by
    have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
    rw [coeff₂_dt, mul_div_assoc, div_self hM, mul_one]

/-- The induction for one series. If `U` is tame at the cutoff `0`, and tameness of `U` up to
any order `M` makes `∂ₜU` tame after the loss of one derivative up to order `M` with a fixed
constant `C` such that `4 C ≤ B K`, then `U` is tame for every cutoff. -/
theorem tame_of_forall_step (h0 : Tame K ρ₀ B 0 U) (hBK : 4 * C ≤ B * K)
    (hstep : ∀ M, Tame K ρ₀ B M U → DTame K ρ₀ C M (dt U)) (M : ℕ) : Tame K ρ₀ B M U := by
  induction M with
  | zero => exact h0
  | succ M ih => exact ih.step_of_dt (hstep M ih) hBK

end

end
end Theory.DoubleSeries
