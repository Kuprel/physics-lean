import math.DoubleSeriesEvalSum

/-!
# Derivatives of the sum of a convergent double power series

Let the formal series `U` converge on the box `|t| < τ`, `|y| < r` (in the sense of
`DoubleSeries.Converges`). This file proves, at every point `z` of the box,

* `hasFDerivAt_eval`: the sum `eval U` is differentiable at `z`, with derivative
  `(s, v) ↦ eval (dt U) z · s + eval (dy U) z · v`, where `dt U` and `dy U` are the formal
  derivatives;
* `hasDerivAt_dt`, `hasDerivAt_dy`: the two partial derivatives of the sum are the sums of the two
  formal derivatives.

The proof differentiates the series term by term on a smaller box around the point, with a
summable bound on the derivatives of the terms that comes from `summable_weighted`. The sums of
the differentiated terms are identified with `eval (dt U)` and `eval (dy U)` by a shift of the
index. Nothing is said about points on the boundary of the box.
-/
namespace Theory.DoubleSeriesEval
noncomputable section
set_option autoImplicit false
open Set (Ioo)
open Theory.DoubleSeries

/-- The derivative in `t` of the term of index `p`: `uₘₙ · m tᵐ⁻¹ · yⁿ`. -/
def dA (U : Formal) (p : ℕ × ℕ) (z : ℝ × ℝ) : ℝ :=
  coeff₂ U p.1 p.2 * ((p.1 : ℝ) * z.1 ^ (p.1 - 1)) * z.2 ^ p.2

/-- The derivative in `y` of the term of index `p`: `uₘₙ · tᵐ · n yⁿ⁻¹`. -/
def dB (U : Formal) (p : ℕ × ℕ) (z : ℝ × ℝ) : ℝ :=
  coeff₂ U p.1 p.2 * z.1 ^ p.1 * ((p.2 : ℝ) * z.2 ^ (p.2 - 1))

/-- The derivative of the term of index `p` at the point `z`, as a linear map. -/
def term' (U : Formal) (p : ℕ × ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  dA U p z • ContinuousLinearMap.fst ℝ ℝ ℝ + dB U p z • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Each term of the series is differentiable. -/
theorem hasFDerivAt_term (U : Formal) (p : ℕ × ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (term U p) (term' U p z) z := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ p.1)
      (((p.1 : ℝ) * z.1 ^ (p.1 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasDerivAt_pow p.1 z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2 ^ p.2)
      (((p.2 : ℝ) * z.2 ^ (p.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hasDerivAt_pow p.2 z.2).comp_hasFDerivAt z hasFDerivAt_snd
  have h3 := (h1.const_mul (coeff₂ U p.1 p.2)).mul h2
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  show coeff₂ U p.1 p.2 * z.1 ^ p.1 * (((p.2 : ℝ) * z.2 ^ (p.2 - 1)) * v.2) +
      z.2 ^ p.2 * (coeff₂ U p.1 p.2 * (((p.1 : ℝ) * z.1 ^ (p.1 - 1)) * v.1)) =
    dA U p z * v.1 + dB U p z * v.2
  unfold dA dB
  ring

/-! ## The shifts of the index -/

/-- The shift `(m, n) ↦ (m + 1, n)`. -/
def shiftT (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, p.2)

/-- The shift `(m, n) ↦ (m, n + 1)`. -/
def shiftY (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + 1)

theorem shiftT_injective : Function.Injective shiftT := fun _ _ h =>
  Prod.ext (Nat.add_right_cancel (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

theorem shiftY_injective : Function.Injective shiftY := fun _ _ h =>
  Prod.ext (Prod.ext_iff.mp h).1 (Nat.add_right_cancel (Prod.ext_iff.mp h).2)

/-- The differentiated terms, shifted, are the terms of the formal derivative in `t`. -/
theorem dA_shiftT (U : Formal) (z : ℝ × ℝ) (p : ℕ × ℕ) :
    dA U (shiftT p) z = term (dt U) p z := by
  show coeff₂ U (p.1 + 1) p.2 * (((p.1 + 1 : ℕ) : ℝ) * z.1 ^ (p.1 + 1 - 1)) * z.2 ^ p.2 =
    coeff₂ (dt U) p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2
  rw [AdSSeries.coeff₂_dt, Nat.add_sub_cancel]
  push_cast
  ring

/-- The differentiated terms, shifted, are the terms of the formal derivative in `y`. -/
theorem dB_shiftY (U : Formal) (z : ℝ × ℝ) (p : ℕ × ℕ) :
    dB U (shiftY p) z = term (dy U) p z := by
  show coeff₂ U p.1 (p.2 + 1) * z.1 ^ p.1 * (((p.2 + 1 : ℕ) : ℝ) * z.2 ^ (p.2 + 1 - 1)) =
    coeff₂ (dy U) p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2
  rw [AdSSeries.coeff₂_dy, Nat.add_sub_cancel]
  push_cast
  ring

theorem dA_eq_zero (U : Formal) (z : ℝ × ℝ) {p : ℕ × ℕ} (h : p ∉ Set.range shiftT) :
    dA U p z = 0 := by
  have h0 : p.1 = 0 := by
    by_contra hne
    exact h ⟨(p.1 - 1, p.2),
      Prod.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)) rfl⟩
  unfold dA
  rw [h0, Nat.cast_zero, zero_mul, mul_zero, zero_mul]

theorem dB_eq_zero (U : Formal) (z : ℝ × ℝ) {p : ℕ × ℕ} (h : p ∉ Set.range shiftY) :
    dB U p z = 0 := by
  have h0 : p.2 = 0 := by
    by_contra hne
    exact h ⟨(p.1, p.2 - 1),
      Prod.ext rfl (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne))⟩
  unfold dB
  rw [h0, Nat.cast_zero, zero_mul, mul_zero]

/-- At a point of the box the differentiated terms sum to the sum of the formal derivative in
`t`. -/
theorem hasSum_dA {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (h1 : |z.1| < τ) (h2 : |z.2| < r) :
    HasSum (fun p : ℕ × ℕ => dA U p z) (eval (dt U) z) := by
  have hs : HasSum (fun p : ℕ × ℕ => term (dt U) p z) (eval (dt U) z) :=
    (summable_term (conv_dt hU) h1 h2).hasSum
  have e : (fun p : ℕ × ℕ => dA U p z) ∘ shiftT = fun p : ℕ × ℕ => term (dt U) p z :=
    funext fun p => dA_shiftT U z p
  rw [← e] at hs
  exact (shiftT_injective.hasSum_iff fun p hp => dA_eq_zero U z hp).mp hs

/-- At a point of the box the differentiated terms sum to the sum of the formal derivative in
`y`. -/
theorem hasSum_dB {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (h1 : |z.1| < τ) (h2 : |z.2| < r) :
    HasSum (fun p : ℕ × ℕ => dB U p z) (eval (dy U) z) := by
  have hs : HasSum (fun p : ℕ × ℕ => term (dy U) p z) (eval (dy U) z) :=
    (summable_term (conv_dy hU) h1 h2).hasSum
  have e : (fun p : ℕ × ℕ => dB U p z) ∘ shiftY = fun p : ℕ × ℕ => term (dy U) p z :=
    funext fun p => dB_shiftY U z p
  rw [← e] at hs
  exact (shiftY_injective.hasSum_iff fun p hp => dB_eq_zero U z hp).mp hs

/-! ## Bounds on the differentiated terms -/

/-- For `0 ≤ a ≤ b` and `0 < b`, `n aⁿ⁻¹ ≤ n bⁿ / b`. -/
theorem nat_mul_pow_pred_le {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ) * a ^ (n - 1) ≤ (n : ℝ) * b ^ n / b := by
  cases n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, zero_div]
  | succ k =>
    have h : b ^ (k + 1) / b = b ^ k := by
      rw [pow_succ, mul_div_assoc, div_self hb.ne', mul_one]
    rw [Nat.add_sub_cancel, mul_div_assoc, h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k) (Nat.cast_nonneg _)

theorem abs_dA_le {U : Formal} {p : ℕ × ℕ} {x : ℝ × ℝ} {τ' r' : ℝ} (hτ : 0 < τ')
    (hx1 : |x.1| ≤ τ') (hx2 : |x.2| ≤ r') :
    |dA U p x| ≤
      (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / τ' := by
  have hk : (p.1 : ℝ) * |x.1| ^ (p.1 - 1) ≤ (p.1 : ℝ) * τ' ^ p.1 / τ' :=
    nat_mul_pow_pred_le hτ (abs_nonneg _) hx1 p.1
  have hy : |x.2| ^ p.2 ≤ r' ^ p.2 := pow_le_pow_left₀ (abs_nonneg _) hx2 p.2
  have hc := abs_nonneg (coeff₂ U p.1 p.2)
  have hn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  calc |dA U p x|
      = |coeff₂ U p.1 p.2| * ((p.1 : ℝ) * |x.1| ^ (p.1 - 1)) * |x.2| ^ p.2 := by
        unfold dA
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hn]
    _ ≤ |coeff₂ U p.1 p.2| * ((p.1 : ℝ) * τ' ^ p.1 / τ') * r' ^ p.2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk hc) hy (pow_nonneg (abs_nonneg _) _)
          (mul_nonneg hc (div_nonneg (mul_nonneg hn (pow_nonneg hτ.le _)) hτ.le))
    _ = (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / τ' := by
        ring

theorem abs_dB_le {U : Formal} {p : ℕ × ℕ} {x : ℝ × ℝ} {τ' r' : ℝ} (hr : 0 < r')
    (hx1 : |x.1| ≤ τ') (hx2 : |x.2| ≤ r') :
    |dB U p x| ≤
      (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / r' := by
  have hk : (p.2 : ℝ) * |x.2| ^ (p.2 - 1) ≤ (p.2 : ℝ) * r' ^ p.2 / r' :=
    nat_mul_pow_pred_le hr (abs_nonneg _) hx2 p.2
  have ht : |x.1| ^ p.1 ≤ τ' ^ p.1 := pow_le_pow_left₀ (abs_nonneg _) hx1 p.1
  have hc := abs_nonneg (coeff₂ U p.1 p.2)
  have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hτ : 0 ≤ τ' := (abs_nonneg _).trans hx1
  calc |dB U p x|
      = |coeff₂ U p.1 p.2| * |x.1| ^ p.1 * ((p.2 : ℝ) * |x.2| ^ (p.2 - 1)) := by
        unfold dB
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hn]
    _ ≤ |coeff₂ U p.1 p.2| * τ' ^ p.1 * ((p.2 : ℝ) * r' ^ p.2 / r') :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht hc) hk
          (mul_nonneg hn (pow_nonneg (abs_nonneg _) _))
          (mul_nonneg hc (pow_nonneg hτ _))
    _ = (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / r' := by
        ring

/-! ## The derivative of the sum -/

/-- The sum of a convergent series is differentiable at every point of the box. Its derivative is
given by the sums of the two formal derivatives. -/
theorem hasFDerivAt_eval {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (h1 : |z.1| < τ) (h2 : |z.2| < r) :
    HasFDerivAt (eval U)
      (eval (dt U) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        eval (dy U) z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  obtain ⟨τ', hτ1, hτ2⟩ := exists_between h1
  obtain ⟨r', hr1, hr2⟩ := exists_between h2
  have hτpos : 0 < τ' := lt_of_le_of_lt (abs_nonneg _) hτ1
  have hrpos : 0 < r' := lt_of_le_of_lt (abs_nonneg _) hr1
  have hs : IsOpen (Ioo (-τ') τ' ×ˢ Ioo (-r') r') := isOpen_Ioo.prod isOpen_Ioo
  have hs' : IsPreconnected (Ioo (-τ') τ' ×ˢ Ioo (-r') r') :=
    ((convex_Ioo (-τ') τ').prod (convex_Ioo (-r') r')).isPreconnected
  have hz : z ∈ Ioo (-τ') τ' ×ˢ Ioo (-r') r' :=
    Set.mem_prod.mpr ⟨abs_lt.mp hτ1, abs_lt.mp hr1⟩
  have hu : Summable fun p : ℕ × ℕ =>
      (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / τ' +
        (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / r' :=
    ((summable_weighted hU hτpos.le hτ2 hrpos.le hr2 1 0).div_const τ').add
      ((summable_weighted hU hτpos.le hτ2 hrpos.le hr2 0 1).div_const r')
  have hbound : ∀ (p : ℕ × ℕ) (x : ℝ × ℝ), x ∈ Ioo (-τ') τ' ×ˢ Ioo (-r') r' →
      ‖term' U p x‖ ≤
        (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / τ' +
          (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) / r' := by
    intro p x hx
    have hx1 : |x.1| ≤ τ' := (abs_lt.mpr (Set.mem_prod.mp hx).1).le
    have hx2 : |x.2| ≤ r' := (abs_lt.mpr (Set.mem_prod.mp hx).2).le
    calc ‖term' U p x‖
        ≤ ‖dA U p x • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖dB U p x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ |dA U p x| * 1 + |dB U p x| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_nonneg _))
      _ = |dA U p x| + |dB U p x| := by rw [mul_one, mul_one]
      _ ≤ _ := add_le_add (abs_dA_le hτpos hx1 hx2) (abs_dB_le hrpos hx1 hx2)
  have key := hasFDerivAt_tsum_of_isPreconnected hu hs hs'
    (fun p x _ => hasFDerivAt_term U p x) hbound hz (summable_term hU h1 h2) hz
  have hsum : ∑' p : ℕ × ℕ, term' U p z =
      eval (dt U) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        eval (dy U) z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (((hasSum_dA hU h1 h2).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hasSum_dB hU h1 h2).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).tsum_eq
  rw [hsum] at key
  exact key

/-- The derivative in `t` of the sum is the sum of the formal derivative in `t`. -/
theorem hasDerivAt_dt {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {t y : ℝ}
    (ht : |t| < τ) (hy : |y| < r) :
    HasDerivAt (fun s => eval U (s, y)) (eval (dt U) (t, y)) t := by
  have h := hasFDerivAt_eval hU (z := (t, y)) ht hy
  have hc : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  refine (h.comp_hasDerivAt t hc).congr_deriv ?_
  show eval (dt U) (t, y) * 1 + eval (dy U) (t, y) * 0 = eval (dt U) (t, y)
  ring

/-- The derivative in `y` of the sum is the sum of the formal derivative in `y`. -/
theorem hasDerivAt_dy {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {t y : ℝ}
    (ht : |t| < τ) (hy : |y| < r) :
    HasDerivAt (fun v => eval U (t, v)) (eval (dy U) (t, y)) y := by
  have h := hasFDerivAt_eval hU (z := (t, y)) ht hy
  have hc : HasDerivAt (fun v : ℝ => (t, v)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  refine (h.comp_hasDerivAt y hc).congr_deriv ?_
  show eval (dt U) (t, y) * 0 + eval (dy U) (t, y) * 1 = eval (dy U) (t, y)
  ring

end
end Theory.DoubleSeriesEval
