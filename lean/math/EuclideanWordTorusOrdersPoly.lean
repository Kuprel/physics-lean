import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import math.EuclideanWordTorusExpansion

/-!
# The Taylor coefficients of `exp (a z + b z²)`

The weight of a pair of Young diagrams in the `1/N` expansion of SU(N) Yang–Mills theory on a
torus is `e^{-t n/2} · exp (-t c z + (t e²/2) z²)` with `z = 1/N` (row 7z). This file studies
the second factor as a function of `z`. Nothing here is specific to gauge theory.

* `quadExpCoeff a b j = ∑_{2l ≤ j} a^(j-2l)/(j-2l)! · b^l/l!` is the coefficient of `zʲ` in the
  product of the exponential series of `a z` and of `b z²`, and
  `orderPoly t c e j = quadExpCoeff (-(t c)) (t e²/2) j` is its value at the exponent of the
  torus expansion (`orderPoly_eq`, by definition). The first three are `1`, `-(t c)` and
  `t² c²/2 + t e²/2` (`orderPoly_zero`, `orderPoly_one`, `orderPoly_two`), and reversing the sign
  of `c` multiplies the `j`-th one by `(-1)ʲ` (`orderPoly_neg`).
* `hasSum_quadExpCoeff`: for every real `z` the series `∑_j quadExpCoeff a b j zʲ` converges
  absolutely, and its sum is `exp (a z + b z²)`. `hasSum_orderPoly` restates this for `orderPoly`,
  and `hasSum_orderPoly_div` puts `z = 1/N`:
  `∑_j orderPoly t c e j / Nʲ = exp (-t c/N + t e²/(2N²))`.
* `abs_exp_quad_sub_le`: for `0 ≤ z ≤ 1` and every `h`,

    `|exp (a z + b z²) - ∑_{j<h} quadExpCoeff a b j zʲ| ≤
        zʰ ((|a|ʰ + |b|ʰ) e^{|a| z + |b| z²} + (∑_{i<h} |a|ⁱ/i!) (∑_{l<h} |b|ˡ/l!))`.

  This is the Taylor remainder at order `h`, with an explicit bound.
  `abs_exp_sub_orderPoly_le` restates it for `orderPoly`.

Both proofs start from the product of the exponential series of `a z` and of `b z²`, a sum over
pairs `(i, l)`. The pairs with `i + 2l < h` give the truncated series
(`sum_quadExpCoeff_mul_pow`). For the series identity, these sets of pairs exhaust all pairs as
`h` grows. For the remainder, both series are truncated at order `h`; each pair with `i, l < h`
and `i + 2l ≥ h` carries at least `zʰ`, and the truncation error of one exponential series is
Mathlib's bound `|eˣ - ∑_{m<h} xᵐ/m!| ≤ |x|ʰ e^{|x|}`.

The expansion of the partition function uses the remainder bound, not the series identity: the
bound has to be summed over all pairs of diagrams. The convergence of the series for one pair of
numbers `(c, e)` says nothing about convergence of the `1/N` series of the partition function,
whose coefficients are sums over all pairs of diagrams.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Finset
open scoped Nat

/-! ## The coefficients -/

/-- The coefficient of `zʲ` in the product of the exponential series of `a z` and of `b z²`:
the sum over `l` with `2 l ≤ j` of `a^(j-2l)/(j-2l)! · b^l/l!`. -/
def quadExpCoeff (a b : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ range (j / 2 + 1), a ^ (j - 2 * l) / (j - 2 * l)! * (b ^ l / l !)

/-- The polynomial `p_j(c, e)` multiplying `N⁻ʲ` in the expansion of
`exp (-t c/N + t e²/(2N²))`: the sum over `l` with `2 l ≤ j` of
`(-(t c))^(j-2l)/(j-2l)! · (t e²/2)^l/l!`. -/
def orderPoly (t c e : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ range (j / 2 + 1),
    (-(t * c)) ^ (j - 2 * l) / (j - 2 * l)! * ((t * e ^ 2 / 2) ^ l / l !)

/-- `orderPoly t c e j` is `quadExpCoeff` at `a = -(t c)` and `b = t e²/2`, by definition. -/
theorem orderPoly_eq (t c e : ℝ) (j : ℕ) :
    orderPoly t c e j = quadExpCoeff (-(t * c)) (t * e ^ 2 / 2) j := rfl

/-- The constant coefficient is `1`. -/
theorem quadExpCoeff_zero (a b : ℝ) : quadExpCoeff a b 0 = 1 := by
  simp [quadExpCoeff]

/-- The coefficient of `z` is `a`. -/
theorem quadExpCoeff_one (a b : ℝ) : quadExpCoeff a b 1 = a := by
  simp [quadExpCoeff]

/-- The coefficient of `z²` is `a²/2 + b`. -/
theorem quadExpCoeff_two (a b : ℝ) : quadExpCoeff a b 2 = a ^ 2 / 2 + b := by
  simp [quadExpCoeff, Finset.sum_range_succ]

/-- Reversing the sign of `a` multiplies the `j`-th coefficient by `(-1)ʲ`. -/
theorem quadExpCoeff_neg (a b : ℝ) (j : ℕ) :
    quadExpCoeff (-a) b j = (-1) ^ j * quadExpCoeff a b j := by
  unfold quadExpCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : 2 * l ≤ j := by
    have := Finset.mem_range.mp hl
    omega
  have e1 : (-1 : ℝ) ^ j = (-1) ^ (j - 2 * l) := by
    have h := pow_add (-1 : ℝ) (j - 2 * l) (2 * l)
    rw [Nat.sub_add_cancel hl', pow_mul] at h
    rw [h]
    norm_num
  rw [e1, neg_pow a (j - 2 * l)]
  ring

/-- The constant term is `1`. -/
theorem orderPoly_zero (t c e : ℝ) : orderPoly t c e 0 = 1 := by
  rw [orderPoly_eq, quadExpCoeff_zero]

/-- The coefficient of `1/N` is `-(t c)`. -/
theorem orderPoly_one (t c e : ℝ) : orderPoly t c e 1 = -(t * c) := by
  rw [orderPoly_eq, quadExpCoeff_one]

/-- The coefficient of `1/N²` is `t² c²/2 + t e²/2`. -/
theorem orderPoly_two (t c e : ℝ) :
    orderPoly t c e 2 = t ^ 2 * c ^ 2 / 2 + t * e ^ 2 / 2 := by
  rw [orderPoly_eq, quadExpCoeff_two]
  ring

/-- **Parity.** Reversing the sign of `c` multiplies `p_j` by `(-1)ʲ`. -/
theorem orderPoly_neg (t c e : ℝ) (j : ℕ) :
    orderPoly t (-c) e j = (-1) ^ j * orderPoly t c e j := by
  rw [orderPoly_eq, orderPoly_eq, ← quadExpCoeff_neg]
  congr 1
  ring

/-! ## The truncated series as a sum over pairs -/

/-- The monomial of the pair `(i, l)` in the product of the exponential series of `a z` and of
`b z²`: `aⁱ/i! · bˡ/l! · z^(i+2l)`. -/
def quadTerm (a b z : ℝ) (p : ℕ × ℕ) : ℝ :=
  a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) * z ^ (p.1 + 2 * p.2)

/-- The truncated series `∑_{j<h} quadExpCoeff a b j zʲ` is the sum of the monomials of the
pairs `(i, l)` with `i + 2l < h`. -/
theorem sum_quadExpCoeff_mul_pow (a b z : ℝ) (h : ℕ) :
    ∑ j ∈ range h, quadExpCoeff a b j * z ^ j =
      ∑ p ∈ (range h ×ˢ range h).filter (fun p => p.1 + 2 * p.2 < h), quadTerm a b z p := by
  have e1 : ∀ j ∈ range h, quadExpCoeff a b j * z ^ j =
      ∑ l ∈ range (j / 2 + 1), a ^ (j - 2 * l) / (j - 2 * l)! * (b ^ l / l !) * z ^ j := by
    intro j _
    rw [quadExpCoeff, Finset.sum_mul]
  rw [Finset.sum_congr rfl e1, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (Σ _ : ℕ, ℕ) => (x.1 - 2 * x.2, x.2))
    (fun p : ℕ × ℕ => (⟨p.1 + 2 * p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨i, l⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨j, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    show (⟨j - 2 * l + 2 * l, l⟩ : Σ _ : ℕ, ℕ) = ⟨j, l⟩
    rw [Nat.sub_add_cancel (by omega)]
  · rintro ⟨i, l⟩ -
    show (i + 2 * l - 2 * l, l) = (i, l)
    rw [Nat.add_sub_cancel]
  · rintro ⟨j, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    show a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ)) * z ^ j =
      a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ)) * z ^ (j - 2 * l + 2 * l)
    rw [Nat.sub_add_cancel (by omega)]

/-- The product of the two truncated exponential series is the sum of the monomials of all pairs
`(i, l)` with `i, l < h`. -/
theorem truncExp_mul_truncExp (a b z : ℝ) (h : ℕ) :
    (∑ i ∈ range h, (a * z) ^ i / i !) * (∑ l ∈ range h, (b * z ^ 2) ^ l / l !) =
      ∑ p ∈ range h ×ˢ range h, quadTerm a b z p := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  show (a * z) ^ p.1 / (p.1 ! : ℝ) * ((b * z ^ 2) ^ p.2 / (p.2 ! : ℝ)) =
    a ^ p.1 / (p.1 ! : ℝ) * (b ^ p.2 / (p.2 ! : ℝ)) * z ^ (p.1 + 2 * p.2)
  ring

/-! ## The full series -/

section Series

open Filter Topology

/-- The exponential series of a real number. -/
theorem hasSum_realExpSeries (x : ℝ) :
    HasSum (fun i : ℕ => x ^ i / (i ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The monomials of all pairs `(i, l)` sum to `exp (a z + b z²)`, for every real `z`. -/
theorem hasSum_quadTerm (a b z : ℝ) :
    HasSum (quadTerm a b z) (Real.exp (a * z + b * z ^ 2)) := by
  have hfg := summable_mul_of_summable_norm
    (NormedSpace.norm_expSeries_div_summable (a * z))
    (NormedSpace.norm_expSeries_div_summable (b * z ^ 2))
  have hAB := (hasSum_realExpSeries (a * z)).mul (hasSum_realExpSeries (b * z ^ 2)) hfg
  have e : quadTerm a b z = fun p : ℕ × ℕ =>
      (a * z) ^ p.1 / (p.1 ! : ℝ) * ((b * z ^ 2) ^ p.2 / (p.2 ! : ℝ)) := by
    funext p
    show a ^ p.1 / (p.1 ! : ℝ) * (b ^ p.2 / (p.2 ! : ℝ)) * z ^ (p.1 + 2 * p.2) =
      (a * z) ^ p.1 / (p.1 ! : ℝ) * ((b * z ^ 2) ^ p.2 / (p.2 ! : ℝ))
    ring
  rw [e, Real.exp_add]
  exact hAB

/-- The truncations of the series converge to `exp (a z + b z²)`, for every real `z`: the pairs
`(i, l)` with `i + 2l < h` exhaust all pairs as `h` grows. -/
theorem tendsto_sum_quadExpCoeff (a b z : ℝ) :
    Tendsto (fun h : ℕ => ∑ j ∈ range h, quadExpCoeff a b j * z ^ j) atTop
      (𝓝 (Real.exp (a * z + b * z ^ 2))) := by
  have hF : Tendsto (fun h : ℕ =>
      (range h ×ˢ range h).filter (fun p : ℕ × ℕ => p.1 + 2 * p.2 < h)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone ?_ (fun p => ⟨p.1 + 2 * p.2 + 1, ?_⟩)
    · intro h k hk p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  refine ((hasSum_quadTerm a b z).comp hF).congr fun h => ?_
  exact (sum_quadExpCoeff_mul_pow a b z h).symm

/-- `|quadExpCoeff a b j| ≤ quadExpCoeff |a| |b| j`. -/
theorem abs_quadExpCoeff_le_abs (a b : ℝ) (j : ℕ) :
    |quadExpCoeff a b j| ≤ quadExpCoeff |a| |b| j := by
  unfold quadExpCoeff
  calc |∑ l ∈ range (j / 2 + 1), a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ))|
      ≤ ∑ l ∈ range (j / 2 + 1),
          |a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l ∈ range (j / 2 + 1),
          |a| ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (|b| ^ l / (l ! : ℝ)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]

/-- **The series.** For every real `z` the series with coefficients `quadExpCoeff a b j` converges
absolutely, and its sum is `exp (a z + b z²)`. -/
theorem hasSum_quadExpCoeff (a b z : ℝ) :
    HasSum (fun j : ℕ => quadExpCoeff a b j * z ^ j) (Real.exp (a * z + b * z ^ 2)) := by
  have hnn : ∀ j : ℕ, 0 ≤ quadExpCoeff |a| |b| j * |z| ^ j := by
    intro j
    unfold quadExpCoeff
    exact mul_nonneg (Finset.sum_nonneg fun l _ => by positivity) (by positivity)
  have hmaj : Summable fun j : ℕ => quadExpCoeff |a| |b| j * |z| ^ j :=
    ((hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr (tendsto_sum_quadExpCoeff |a| |b| |z|)).summable
  have hnorm : Summable fun j : ℕ => ‖quadExpCoeff a b j * z ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (abs_quadExpCoeff_le_abs a b j) (by positivity)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr (tendsto_sum_quadExpCoeff a b z)

/-- **The series for `orderPoly`.** For every real `z`,
`∑_j orderPoly t c e j zʲ = exp (-(t c) z + (t e²/2) z²)`. -/
theorem hasSum_orderPoly (t c e z : ℝ) :
    HasSum (fun j : ℕ => orderPoly t c e j * z ^ j)
      (Real.exp (-(t * c) * z + t * e ^ 2 / 2 * z ^ 2)) :=
  hasSum_quadExpCoeff (-(t * c)) (t * e ^ 2 / 2) z

/-- The same series at `z = 1/N`, in the form in which the exponent appears in the weights:
`∑_j orderPoly t c e j / Nʲ = exp (-t c/N + t e²/(2N²))`. -/
theorem hasSum_orderPoly_div (t c e : ℝ) (N : ℕ) :
    HasSum (fun j : ℕ => orderPoly t c e j / (N : ℝ) ^ j)
      (Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) := by
  have h := hasSum_orderPoly t c e (N : ℝ)⁻¹
  have e1 : -(t * c) * (N : ℝ)⁻¹ + t * e ^ 2 / 2 * (N : ℝ)⁻¹ ^ 2 =
      -(t * c) / N + t / 2 * e ^ 2 / N ^ 2 := by ring
  have e2 : (fun j : ℕ => orderPoly t c e j * (N : ℝ)⁻¹ ^ j) =
      fun j : ℕ => orderPoly t c e j / (N : ℝ) ^ j := by
    funext j
    rw [inv_pow, div_eq_mul_inv]
  rw [e1, e2] at h
  exact h

end Series

/-! ## Bounds -/

/-- Dividing a nonnegative number by a factorial does not increase it. -/
private theorem div_factorial_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x / (k ! : ℝ) ≤ x :=
  div_le_self hx (Nat.one_le_cast_iff_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- `|eˣ - ∑_{m<k} xᵐ/m!| ≤ |x|ᵏ e^{|x|}` for every real `x`: Mathlib's bound for the complex
exponential, read on the real line. -/
theorem abs_exp_sub_sum_le (x : ℝ) (k : ℕ) :
    |Real.exp x - ∑ m ∈ range k, x ^ m / (m ! : ℝ)| ≤ |x| ^ k * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) k
  have e : ((Real.exp x - ∑ m ∈ range k, x ^ m / (m ! : ℝ) : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - ∑ m ∈ range k, (x : ℂ) ^ m / (m.factorial : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- A truncated exponential series is at most `e^{|x|}` in absolute value. -/
theorem abs_sum_range_le_exp (x : ℝ) (k : ℕ) :
    |∑ i ∈ range k, x ^ i / (i ! : ℝ)| ≤ Real.exp |x| := by
  calc |∑ i ∈ range k, x ^ i / (i ! : ℝ)| ≤ ∑ i ∈ range k, |x ^ i / (i ! : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range k, |x| ^ i / (i ! : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_div, abs_pow, Nat.abs_cast]
    _ ≤ Real.exp |x| := Real.sum_le_exp_of_nonneg (abs_nonneg x) k

/-- A monomial with `h ≤ i + 2l` is at most `|a|ⁱ/i! · |b|ˡ/l! · zʰ`, for `0 ≤ z ≤ 1`. -/
theorem abs_quadTerm_le (a b : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {h : ℕ} {p : ℕ × ℕ}
    (hp : h ≤ p.1 + 2 * p.2) :
    |quadTerm a b z p| ≤ |a| ^ p.1 / p.1 ! * (|b| ^ p.2 / p.2 !) * z ^ h := by
  have h0 : 0 ≤ |a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)) := by positivity
  rw [quadTerm, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, Nat.abs_cast,
    Nat.abs_cast, abs_of_nonneg (pow_nonneg hz0 _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0 hz1 hp) h0

/-- The pairs `(i, l)` with `i, l < h` and `i + 2l ≥ h` contribute at most
`zʰ (∑_{i<h} |a|ⁱ/i!) (∑_{l<h} |b|ˡ/l!)`. -/
theorem abs_tail_le (a b : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℕ) :
    |∑ p ∈ (range h ×ˢ range h).filter (fun p => ¬ p.1 + 2 * p.2 < h), quadTerm a b z p| ≤
      z ^ h * ((∑ i ∈ range h, |a| ^ i / i !) * ∑ l ∈ range h, |b| ^ l / l !) := by
  have h0 : ∀ p : ℕ × ℕ, 0 ≤ |a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)) * z ^ h :=
    fun p => mul_nonneg (by positivity) (pow_nonneg hz0 h)
  calc |∑ p ∈ (range h ×ˢ range h).filter (fun p => ¬ p.1 + 2 * p.2 < h), quadTerm a b z p|
      ≤ ∑ p ∈ (range h ×ˢ range h).filter (fun p => ¬ p.1 + 2 * p.2 < h),
          |quadTerm a b z p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (range h ×ˢ range h).filter (fun p => ¬ p.1 + 2 * p.2 < h),
          |a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)) * z ^ h :=
        Finset.sum_le_sum fun p hp =>
          abs_quadTerm_le a b hz0 hz1 (not_lt.mp (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ range h ×ˢ range h,
          |a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)) * z ^ h :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => h0 p
    _ = z ^ h * ((∑ i ∈ range h, |a| ^ i / i !) * ∑ l ∈ range h, |b| ^ l / l !) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        show |a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)) * z ^ h =
          z ^ h * (|a| ^ p.1 / (p.1 ! : ℝ) * (|b| ^ p.2 / (p.2 ! : ℝ)))
        ring

/-- **Truncating `exp (a z + b z²)`.** For `0 ≤ z ≤ 1` the truncation at order `h` of the series
with coefficients `quadExpCoeff a b j` differs from `exp (a z + b z²)` by at most `zʰ` times an
explicit factor. -/
theorem abs_exp_quad_sub_le (a b : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℕ) :
    |Real.exp (a * z + b * z ^ 2) - ∑ j ∈ range h, quadExpCoeff a b j * z ^ j| ≤
      z ^ h * ((|a| ^ h + |b| ^ h) * Real.exp (|a| * z + |b| * z ^ 2) +
        (∑ i ∈ range h, |a| ^ i / i !) * ∑ l ∈ range h, |b| ^ l / l !) := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ range h, (a * z) ^ i / (i ! : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ l ∈ range h, (b * z ^ 2) ^ l / (l ! : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ p ∈ (range h ×ˢ range h).filter
      (fun p => ¬ p.1 + 2 * p.2 < h), quadTerm a b z p := ⟨_, rfl⟩
  have hsplit : A * B = ∑ j ∈ range h, quadExpCoeff a b j * z ^ j + R := by
    rw [hA, hB, hR, truncExp_mul_truncExp, sum_quadExpCoeff_mul_pow,
      Finset.sum_filter_add_sum_filter_not]
  have eaz : |a * z| = |a| * z := by rw [abs_mul, abs_of_nonneg hz0]
  have ebz : |b * z ^ 2| = |b| * z ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
  have h1 : |Real.exp (a * z) - A| ≤ (|a| * z) ^ h * Real.exp (|a| * z) := by
    rw [hA, ← eaz]
    exact abs_exp_sub_sum_le _ _
  have h2 : |Real.exp (b * z ^ 2) - B| ≤ (|b| * z ^ 2) ^ h * Real.exp (|b| * z ^ 2) := by
    rw [hB, ← ebz]
    exact abs_exp_sub_sum_le _ _
  have h3 : |A| ≤ Real.exp (|a| * z) := by
    rw [hA, ← eaz]
    exact abs_sum_range_le_exp _ _
  have h4 : |R| ≤ z ^ h * ((∑ i ∈ range h, |a| ^ i / (i ! : ℝ)) *
      ∑ l ∈ range h, |b| ^ l / (l ! : ℝ)) := by
    rw [hR]
    exact abs_tail_le a b hz0 hz1 h
  have hzh0 : 0 ≤ z ^ h := pow_nonneg hz0 h
  have hzh1 : z ^ h ≤ 1 := pow_le_one₀ hz0 hz1
  have hE2 : Real.exp (b * z ^ 2) ≤ Real.exp (|b| * z ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg z))
  have hdec : Real.exp (a * z + b * z ^ 2) - ∑ j ∈ range h, quadExpCoeff a b j * z ^ j =
      (Real.exp (a * z) - A) * Real.exp (b * z ^ 2) + A * (Real.exp (b * z ^ 2) - B) + R := by
    rw [Real.exp_add]
    linear_combination hsplit
  have t1 : |(Real.exp (a * z) - A) * Real.exp (b * z ^ 2)| ≤
      z ^ h * (|a| ^ h * Real.exp (|a| * z + |b| * z ^ 2)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
    calc |Real.exp (a * z) - A| * Real.exp (b * z ^ 2)
        ≤ (|a| * z) ^ h * Real.exp (|a| * z) * Real.exp (|b| * z ^ 2) :=
          mul_le_mul h1 hE2 (Real.exp_pos _).le
            (mul_nonneg (pow_nonneg (mul_nonneg (abs_nonneg a) hz0) h) (Real.exp_pos _).le)
      _ = z ^ h * (|a| ^ h * (Real.exp (|a| * z) * Real.exp (|b| * z ^ 2))) := by ring
  have t2 : |A * (Real.exp (b * z ^ 2) - B)| ≤
      z ^ h * (|b| ^ h * Real.exp (|a| * z + |b| * z ^ 2)) := by
    have hz2 : (z ^ 2) ^ h ≤ z ^ h := by
      have e : (z ^ 2) ^ h = z ^ h * z ^ h := by ring
      rw [e]
      exact mul_le_of_le_one_right hzh0 hzh1
    rw [abs_mul, Real.exp_add]
    calc |A| * |Real.exp (b * z ^ 2) - B|
        ≤ Real.exp (|a| * z) * ((|b| * z ^ 2) ^ h * Real.exp (|b| * z ^ 2)) :=
          mul_le_mul h3 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = (z ^ 2) ^ h * (|b| ^ h * (Real.exp (|a| * z) * Real.exp (|b| * z ^ 2))) := by ring
      _ ≤ z ^ h * (|b| ^ h * (Real.exp (|a| * z) * Real.exp (|b| * z ^ 2))) :=
          mul_le_mul_of_nonneg_right hz2 (by positivity)
  rw [hdec]
  calc |(Real.exp (a * z) - A) * Real.exp (b * z ^ 2) + A * (Real.exp (b * z ^ 2) - B) + R|
      ≤ |(Real.exp (a * z) - A) * Real.exp (b * z ^ 2)| +
          |A * (Real.exp (b * z ^ 2) - B)| + |R| := abs_add_three _ _ _
    _ ≤ z ^ h * (|a| ^ h * Real.exp (|a| * z + |b| * z ^ 2)) +
          z ^ h * (|b| ^ h * Real.exp (|a| * z + |b| * z ^ 2)) +
          z ^ h * ((∑ i ∈ range h, |a| ^ i / (i ! : ℝ)) *
            ∑ l ∈ range h, |b| ^ l / (l ! : ℝ)) := add_le_add (add_le_add t1 t2) h4
    _ = z ^ h * ((|a| ^ h + |b| ^ h) * Real.exp (|a| * z + |b| * z ^ 2) +
          (∑ i ∈ range h, |a| ^ i / (i ! : ℝ)) * ∑ l ∈ range h, |b| ^ l / (l ! : ℝ)) := by
        ring

/-- **The Taylor property of `orderPoly`.** For `0 ≤ z ≤ 1`, the polynomials `orderPoly t c e j`
are the coefficients of the expansion of `exp (-(t c) z + (t e²/2) z²)` in powers of `z`, with a
remainder of order `zʰ`. -/
theorem abs_exp_sub_orderPoly_le (t c e : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℕ) :
    |Real.exp (-(t * c) * z + t * e ^ 2 / 2 * z ^ 2) - ∑ j ∈ range h, orderPoly t c e j * z ^ j| ≤
      z ^ h * ((|-(t * c)| ^ h + |t * e ^ 2 / 2| ^ h) *
          Real.exp (|-(t * c)| * z + |t * e ^ 2 / 2| * z ^ 2) +
        (∑ i ∈ range h, |-(t * c)| ^ i / (i ! : ℝ)) *
          ∑ l ∈ range h, |t * e ^ 2 / 2| ^ l / (l ! : ℝ)) :=
  abs_exp_quad_sub_le (-(t * c)) (t * e ^ 2 / 2) hz0 hz1 h

/-! ## Polynomial bounds on the coefficients -/

/-- A truncated exponential series of a number in `[0, U]`, `U ≥ 1`, is at most `h Uʰ`. -/
theorem sum_range_div_factorial_le {x U : ℝ} (hx0 : 0 ≤ x) (hxU : x ≤ U) (hU : 1 ≤ U) (h : ℕ) :
    ∑ i ∈ range h, x ^ i / (i ! : ℝ) ≤ h * U ^ h := by
  have hterm : ∀ i ∈ range h, x ^ i / (i ! : ℝ) ≤ U ^ h := by
    intro i hi
    calc x ^ i / (i ! : ℝ) ≤ x ^ i := div_factorial_le (pow_nonneg hx0 i) i
      _ ≤ U ^ i := pow_le_pow_left₀ hx0 hxU i
      _ ≤ U ^ h := pow_le_pow_right₀ hU (Finset.mem_range.mp hi).le
  calc ∑ i ∈ range h, x ^ i / (i ! : ℝ) ≤ ∑ _i ∈ range h, U ^ h := Finset.sum_le_sum hterm
    _ = h * U ^ h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If `|a|, |b| ≤ U` with `U ≥ 1`, then `|quadExpCoeff a b j| ≤ (j + 1) Uʲ`. -/
theorem abs_quadExpCoeff_le {a b U : ℝ} (ha : |a| ≤ U) (hb : |b| ≤ U) (hU : 1 ≤ U) (j : ℕ) :
    |quadExpCoeff a b j| ≤ (j + 1) * U ^ j := by
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hterm : ∀ l ∈ range (j / 2 + 1),
      |a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ))| ≤ U ^ j := by
    intro l hl
    have hl' : 2 * l ≤ j := by
      have := Finset.mem_range.mp hl
      omega
    have h1 : |a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ)| ≤ U ^ (j - 2 * l) := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact (div_factorial_le (pow_nonneg (abs_nonneg a) _) _).trans
        (pow_le_pow_left₀ (abs_nonneg a) ha _)
    have h2 : |b ^ l / (l ! : ℝ)| ≤ U ^ l := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact (div_factorial_le (pow_nonneg (abs_nonneg b) _) _).trans
        (pow_le_pow_left₀ (abs_nonneg b) hb _)
    rw [abs_mul]
    calc |a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ)| * |b ^ l / (l ! : ℝ)|
        ≤ U ^ (j - 2 * l) * U ^ l := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hU0 _)
      _ = U ^ (j - 2 * l + l) := (pow_add U _ _).symm
      _ ≤ U ^ j := pow_le_pow_right₀ hU (by omega)
  unfold quadExpCoeff
  calc |∑ l ∈ range (j / 2 + 1), a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ))|
      ≤ ∑ l ∈ range (j / 2 + 1),
          |a ^ (j - 2 * l) / ((j - 2 * l)! : ℝ) * (b ^ l / (l ! : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range (j / 2 + 1), U ^ j := Finset.sum_le_sum hterm
    _ = ((j / 2 + 1 : ℕ) : ℝ) * U ^ j := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (j + 1) * U ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hU0 j)
        have hj : j / 2 + 1 ≤ j + 1 := by omega
        exact_mod_cast hj

/-- If `|a|, |b| ≤ U` with `U ≥ 1` and `0 ≤ z ≤ 1`, the truncated series is at most `h² Uʰ` in
absolute value. -/
theorem abs_sum_quadExpCoeff_le {a b U z : ℝ} (ha : |a| ≤ U) (hb : |b| ≤ U) (hU : 1 ≤ U)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℕ) :
    |∑ j ∈ range h, quadExpCoeff a b j * z ^ j| ≤ (h : ℝ) ^ 2 * U ^ h := by
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hterm : ∀ j ∈ range h, |quadExpCoeff a b j * z ^ j| ≤ h * U ^ h := by
    intro j hj
    have hj' : j + 1 ≤ h := Finset.mem_range.mp hj
    have h1 := abs_quadExpCoeff_le ha hb hU j
    have h2 : z ^ j ≤ 1 := pow_le_one₀ hz0 hz1
    have h3 : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj'
    have h4 : U ^ j ≤ U ^ h := pow_le_pow_right₀ hU (by omega)
    have h5 : (0 : ℝ) ≤ (j + 1) * U ^ j := mul_nonneg (by positivity) (pow_nonneg hU0 j)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hz0 j)]
    calc |quadExpCoeff a b j| * z ^ j ≤ (j + 1) * U ^ j * 1 :=
          mul_le_mul h1 h2 (pow_nonneg hz0 j) h5
      _ = (j + 1) * U ^ j := mul_one _
      _ ≤ h * U ^ h := mul_le_mul h3 h4 (pow_nonneg hU0 j) (Nat.cast_nonneg h)
  calc |∑ j ∈ range h, quadExpCoeff a b j * z ^ j|
      ≤ ∑ j ∈ range h, |quadExpCoeff a b j * z ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range h, (h : ℝ) * U ^ h := Finset.sum_le_sum hterm
    _ = (h : ℝ) ^ 2 * U ^ h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end
end Theory.EuclideanWord.Strings
