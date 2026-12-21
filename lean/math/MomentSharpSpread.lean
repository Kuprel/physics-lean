import math.SymmetricMomentsEnvelope

/-!
# The spread inequality for moments of finitely many atoms

Take nonnegative weights `cₖ` at positive points `xₖ` (finitely many) and write
`L(t) = ∑ₖ cₖ xₖ^t` for real orders `t` (`power c x t`). For `0 < a < b` and `L(0) > 0` put

  `A = √(L(-a) L(a)) / L(0)`,   `B = √(L(-b) L(b)) / L(0)`.

`spreads` proves `1 ≤ A`, `1 ≤ B` and

  `A ≤ C(B)`,   `C(z) = curve (a/b) z = cosh ((a/b) arcosh z)`.

This is the lower envelope `B ≥ cosh ((b/a) arcosh A)` of `SymmetricMoments.envelope`, applied to
the counting measure on the atoms with weight `c` and variable `log x`, and inverted. The
inequality is sharp: two atoms `e^{±τ}` of equal weight give `A = cosh (a τ)` and
`B = cosh (b τ)`, hence `A = C(B)` (this computation is not formalized here; the repository's
`SymmetricMoments.two_point` attains every admissible pair of spreads by a two-point law). The
naive symmetrization `A² = E cosh (a (U - U'))` would only give the weaker `A² ≤ C(B²)`.

For `0 ≤ γ ≤ 1` the curve `C = curve γ` is increasing on `[1, ∞)` (`curve_mono`) and `C(z)/z`
is decreasing there (`curve_ratio`, from the elementary `cosh_ratio`). `curve_upper` gives
`C(z) ≤ ((2z)^γ + 1)/2`. Two consequences are used for the optimal constants:

* `fit_bound`: if `α ≤ √(L(-a) L(a))`, `√(L(-b) L(b)) ≤ β` and `L(0) ≤ Φ ≤ β`, then
  `α ≤ Φ · C(β/Φ)`;
* `ratio_bound`: if `σ A ≤ A'` and `σ A B' ≤ A' B` for the spreads `A', B'` of `L`, with
  `B ≥ 1`, then `σ A ≤ C(B)`.

`gain_cross` is the elementary step that removes a gain shared by two ratio readings.

Nothing here concerns infinitely many atoms; the module only treats finite sums.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Finset

/-- Moments of finitely many atoms: weights `c k` at the points `x k`, at the real order `t`. -/
def power {κ : Type*} [Fintype κ] (c x : κ → ℝ) (t : ℝ) : ℝ := ∑ k, c k * x k ^ t

/-- The comparison curve `C(z) = cosh (γ arcosh z)`. -/
def curve (γ z : ℝ) : ℝ := cosh (γ * arcosh z)

/-- `cosh (γ z) / cosh z` decreases in `z ≥ 0` when `0 ≤ γ ≤ 1`, in product form. -/
theorem cosh_ratio {γ y z : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (y0 : 0 ≤ y) (yz : y ≤ z) :
    cosh (γ * z) * cosh y ≤ cosh (γ * y) * cosh z := by
  have e1 : cosh (γ * z) * cosh y = (cosh (γ * z + y) + cosh (γ * z - y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  have e2 : cosh (γ * y) * cosh z = (cosh (z + γ * y) + cosh (z - γ * y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  have a1 := mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr yz)
  have a2 := mul_nonneg g0 (sub_nonneg.mpr yz)
  have a3 := mul_nonneg (sub_nonneg.mpr g1) (add_nonneg y0 (y0.trans yz))
  have a4 := mul_nonneg g0 y0
  have h1 : cosh (γ * z + y) ≤ cosh (z + γ * y) := by
    rw [cosh_le_cosh, abs_of_nonneg (show (0:ℝ) ≤ γ * z + y by nlinarith),
      abs_of_nonneg (show (0:ℝ) ≤ z + γ * y by nlinarith)]
    nlinarith
  have h2 : cosh (γ * z - y) ≤ cosh (z - γ * y) := by
    rw [cosh_le_cosh, abs_of_nonneg (show (0:ℝ) ≤ z - γ * y by nlinarith), abs_le]
    constructor <;> nlinarith
  rw [e1, e2]
  linarith

theorem curve_mono {γ z w : ℝ} (g0 : 0 ≤ γ) (z1 : 1 ≤ z) (zw : z ≤ w) :
    curve γ z ≤ curve γ w := by
  have a := arcosh_nonneg z1
  have b : arcosh z ≤ arcosh w := (arcosh_le_arcosh (by linarith) (by linarith)).mpr zw
  unfold curve
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg g0 a), abs_of_nonneg (mul_nonneg g0 (a.trans b))]
  exact mul_le_mul_of_nonneg_left b g0

/-- `C(z)/z` is decreasing on `[1, ∞)`, in product form. -/
theorem curve_ratio {γ z w : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (z1 : 1 ≤ z) (zw : z ≤ w) :
    z * curve γ w ≤ w * curve γ z := by
  have h := cosh_ratio g0 g1 (arcosh_nonneg z1)
    ((arcosh_le_arcosh (by linarith) (by linarith)).mpr zw)
  rw [cosh_arcosh z1, cosh_arcosh (z1.trans zw)] at h
  unfold curve
  linarith

theorem curve_upper {γ z : ℝ} (g0 : 0 ≤ γ) (z1 : 1 ≤ z) :
    curve γ z ≤ (exp (γ * log (2 * z)) + 1) / 2 := by
  have a := arcosh_nonneg z1
  have b : arcosh z ≤ log (2 * z) := by
    rw [le_log_iff_exp_le (show (0:ℝ) < 2 * z by linarith), exp_arcosh z1]
    have : √(z ^ 2 - 1) ≤ z := (sqrt_le_left (by linarith)).mpr (by linarith)
    linarith
  have c : exp (-(γ * arcosh z)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g0 a))
  have d : exp (γ * arcosh z) ≤ exp (γ * log (2 * z)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left b g0)
  unfold curve
  rw [cosh_eq]
  linarith

variable {κ : Type*} [Fintype κ] {c x : κ → ℝ}

theorem power_zero (c x : κ → ℝ) : power c x 0 = ∑ k, c k := by
  simp [power]

theorem power_nonneg (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (t : ℝ) : 0 ≤ power c x t :=
  sum_nonneg fun k _ => mul_nonneg (hc k) (rpow_pos_of_pos (hx k) t).le

theorem power_pos (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (h : 0 < power c x 0) (t : ℝ) :
    0 < power c x t := by
  rw [power_zero] at h
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := c)
    (by simpa using h)
  unfold power
  exact lt_of_lt_of_le (mul_pos hk (rpow_pos_of_pos (hx k) t))
    (single_le_sum (f := fun j => c j * x j ^ t)
      (fun j _ => mul_nonneg (hc j) (rpow_pos_of_pos (hx j) t).le) (mem_univ k))

/-- **The spread inequality.** For moments of finitely many atoms, the normalized geometric
means `A` (at distance `a`) and `B` (at distance `b > a`) satisfy `1 ≤ A`, `1 ≤ B` and
`A ≤ cosh ((a/b) arcosh B)`. -/
theorem spreads {a b : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (h0 : 0 < power c x 0)
    (p : 0 < a) (q : a < b) :
    1 ≤ √(power c x (-a) * power c x a) / power c x 0 ∧
    1 ≤ √(power c x (-b) * power c x b) / power c x 0 ∧
    √(power c x (-a) * power c x a) / power c x 0 ≤
      curve (a / b) (√(power c x (-b) * power c x b) / power c x 0) := by
  let _ : MeasurableSpace κ := ⊤
  have _ : MeasurableSingletonClass κ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have S (t : ℝ) : SymmetricMoments.Sample (Measure.count : Measure κ) c (fun k => log (x k)) t
      (power c x (-t)) (power c x t) := by
    refine ⟨Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
    · rw [integral_count, power]
      refine sum_congr rfl fun k _ => ?_
      show c k * exp (-(t * log (x k))) = c k * x k ^ (-t)
      rw [rpow_def_of_pos (hx k)]
      congr 2
      ring
    · rw [integral_count, power]
      refine sum_congr rfl fun k _ => ?_
      show c k * exp (t * log (x k)) = c k * x k ^ t
      rw [rpow_def_of_pos (hx k)]
      congr 2
      ring
  have i : Integrable c (Measure.count : Measure κ) := Integrable.of_finite
  have n : 0 ≤ᵐ[(Measure.count : Measure κ)] c := Filter.Eventually.of_forall hc
  have e : (∫ k, c k ∂(Measure.count : Measure κ)) = power c x 0 := by
    rw [integral_count, power_zero]
  have pa := power_pos hc hx h0 a
  have pa' := power_pos hc hx h0 (-a)
  have pb := power_pos hc hx h0 b
  have pb' := power_pos hc hx h0 (-b)
  have m1 := (S a).minimum_one p pa' pa i n
  have m2 := (S b).minimum_one (p.trans q) pb' pb i n
  rw [e] at m1 m2
  have E := SymmetricMoments.envelope (S a) (S b) p q pa' pa pb' pb i n h0 e
  unfold SymmetricMoments.boundary at E
  have hA : 1 ≤ √(power c x (-a) * power c x a) / power c x 0 := (one_le_div h0).mpr m1
  have hB : 1 ≤ √(power c x (-b) * power c x b) / power c x 0 := (one_le_div h0).mpr m2
  refine ⟨hA, hB, ?_⟩
  generalize √(power c x (-a) * power c x a) / power c x 0 = A at hA E ⊢
  generalize √(power c x (-b) * power c x b) / power c x 0 = B at hB E ⊢
  have hθ : 0 ≤ b * (arcosh A / a) :=
    mul_nonneg (p.trans q).le (div_nonneg (arcosh_nonneg hA) p.le)
  have k : b * (arcosh A / a) ≤ arcosh B := by
    have := (arcosh_le_arcosh (cosh_pos _) (show (0:ℝ) < B by linarith)).mpr E
    rwa [arcosh_cosh hθ] at this
  have k2 : arcosh A ≤ a / b * arcosh B := by
    have e2 : a / b * (b * (arcosh A / a)) = arcosh A * (a / a) * (b / b) := by ring
    rw [div_self p.ne', div_self (p.trans q).ne', mul_one, mul_one] at e2
    rw [← e2]
    exact mul_le_mul_of_nonneg_left k (div_nonneg p.le (p.trans q).le)
  unfold curve
  calc A = cosh (arcosh A) := (cosh_arcosh hA).symm
    _ ≤ cosh (a / b * arcosh B) := by
      rw [cosh_le_cosh, abs_of_nonneg (arcosh_nonneg hA),
        abs_of_nonneg (mul_nonneg (div_nonneg p.le (p.trans q).le) (arcosh_nonneg hB))]
      exact k2

/-- A table fitted within a factor: lower bound `α` on the inner geometric mean, upper bound `β`
on the outer one, and `L(0) ≤ Φ ≤ β`, force `α ≤ Φ · C(β/Φ)`. -/
theorem fit_bound {a b α β Φ : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k)
    (p : 0 < a) (q : a < b) (h0 : 0 < power c x 0) (hΦ : power c x 0 ≤ Φ) (hβ : Φ ≤ β)
    (lo : α ≤ √(power c x (-a) * power c x a)) (hi : √(power c x (-b) * power c x b) ≤ β) :
    α ≤ Φ * curve (a / b) (β / Φ) := by
  obtain ⟨-, hB, h⟩ := spreads hc hx h0 p q
  generalize power c x 0 = m at h0 hΦ hB h
  generalize √(power c x (-a) * power c x a) = SA at lo h
  generalize √(power c x (-b) * power c x b) = SB at hi hB h
  have g0 : 0 ≤ a / b := div_nonneg p.le (p.trans q).le
  have g1 : a / b ≤ 1 := (div_le_one (p.trans q)).mpr q.le
  have Φ0 : 0 < Φ := h0.trans_le hΦ
  have β0 : 0 < β := Φ0.trans_le hβ
  have r1 : SB / m ≤ β / m := div_le_div_of_nonneg_right hi h0.le
  have r2 : 1 ≤ β / Φ := (one_le_div Φ0).mpr hβ
  have r3 : β / Φ ≤ β / m := div_le_div_of_nonneg_left β0.le h0 hΦ
  have r4 := curve_ratio g0 g1 r2 r3
  have r5 : m * curve (a / b) (β / m) ≤ Φ * curve (a / b) (β / Φ) := by
    have e1 : m * Φ / β * (β / Φ * curve (a / b) (β / m)) =
        m * curve (a / b) (β / m) * (Φ / Φ) * (β / β) := by ring
    have e2 : m * Φ / β * (β / m * curve (a / b) (β / Φ)) =
        Φ * curve (a / b) (β / Φ) * (m / m) * (β / β) := by ring
    rw [div_self Φ0.ne', div_self β0.ne', mul_one, mul_one] at e1
    rw [div_self h0.ne', div_self β0.ne', mul_one, mul_one] at e2
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_left r4 (div_nonneg (mul_nonneg h0.le Φ0.le) β0.le)
  calc α ≤ SA := lo
    _ = m * (SA / m) := (mul_div_cancel₀ SA h0.ne').symm
    _ ≤ m * curve (a / b) (SB / m) := mul_le_mul_of_nonneg_left h h0.le
    _ ≤ m * curve (a / b) (β / m) := mul_le_mul_of_nonneg_left (curve_mono g0 hB r1) h0.le
    _ ≤ Φ * curve (a / b) (β / Φ) := r5

/-- Spreads constrained by ratio readings: if the moment spreads `A' = SA/L(0)` and
`B' = SB/L(0)` satisfy `σ A ≤ A'` and `σ A B' ≤ A' B` (in cleared form below), with `B ≥ 1`,
then `σ A ≤ C(B)`. -/
theorem ratio_bound {a b σ A B : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k)
    (p : 0 < a) (q : a < b) (h0 : 0 < power c x 0) (hB : 1 ≤ B)
    (u : σ * A * power c x 0 ≤ √(power c x (-a) * power c x a))
    (v : σ * A * √(power c x (-b) * power c x b) ≤ √(power c x (-a) * power c x a) * B) :
    σ * A ≤ curve (a / b) B := by
  obtain ⟨-, hB', h⟩ := spreads hc hx h0 p q
  generalize power c x 0 = m at h0 hB' h u
  generalize √(power c x (-a) * power c x a) = SA at u v h
  generalize √(power c x (-b) * power c x b) = SB at v hB' h
  have g0 : 0 ≤ a / b := div_nonneg p.le (p.trans q).le
  have g1 : a / b ≤ 1 := (div_le_one (p.trans q)).mpr q.le
  have u' : σ * A ≤ SA / m := (le_div_iff₀ h0).mpr u
  have v' : σ * A * (SB / m) ≤ SA / m * B := by
    have e1 : σ * A * (SB / m) = σ * A * SB / m := by ring
    have e2 : SA / m * B = SA * B / m := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right v h0.le
  rcases le_total (SB / m) B with w | w
  · exact u'.trans (h.trans (curve_mono g0 hB' w))
  · have r := curve_ratio g0 g1 hB w
    have pos : 0 < SB / m := lt_of_lt_of_le one_pos hB'
    have t : σ * A * (SB / m) ≤ curve (a / b) B * (SB / m) :=
      calc σ * A * (SB / m) ≤ SA / m * B := v'
        _ ≤ curve (a / b) (SB / m) * B := mul_le_mul_of_nonneg_right h (by linarith)
        _ = B * curve (a / b) (SB / m) := mul_comm _ _
        _ ≤ SB / m * curve (a / b) B := r
        _ = curve (a / b) B * (SB / m) := mul_comm _ _
    exact le_of_mul_le_mul_right t pos

/-- Eliminating a shared gain: `(1-δ) P ≤ g X` and `g Y ≤ (1+δ) Q` with `X, Y ≥ 0` give
`(1-δ) P Y ≤ (1+δ) Q X`. -/
theorem gain_cross {δ P Q X Y g : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (lo : (1 - δ) * P ≤ g * X)
    (hi : g * Y ≤ (1 + δ) * Q) : (1 - δ) * P * Y ≤ (1 + δ) * Q * X :=
  calc (1 - δ) * P * Y ≤ g * X * Y := mul_le_mul_of_nonneg_right lo hY
    _ = g * Y * X := by ring
    _ ≤ (1 + δ) * Q * X := mul_le_mul_of_nonneg_right hi hX

end
end Theory.MomentSharp
