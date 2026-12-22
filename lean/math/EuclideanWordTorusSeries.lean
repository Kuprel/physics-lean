import math.EuclideanWordTorusCorrection
import math.EuclideanWordTorusOrders
import math.UnsolvedTargets

/-!
# SU(N) gauge theory on a torus: the `1/N` expansion to every order

Row 7z found the first two terms of the expansion of Migdal's partition function of SU(N) on a
torus, `torusZSU N t` with `t = λ · area`: no `1/N` term, and an explicit `1/N²` term. This file
gives every term. For `t > 0` and every `h`,

  `Nʰ (torusZSU N t - ∑_{j<h} coefSU j t / Nʲ) → coefSU h t`        (`torusZSU_orders`),

and the remainder is at most `K_h / Nʰ` for all `N ≥ 1` (`torusZSU_orders_bound`), with a
constant `K_h` that depends on `h` and `t`. The coefficient of `N⁻ʲ` is a sum over pairs of Young
diagrams,

  `coefSU j t = ∑_{λ,μ} e^{-t(|λ|+|μ|)/2} · p_j(c(λ) + c(μ), |λ| - |μ|)`,

where `c` is the content and `p_j(c, e) = orderPoly t c e j` is the coefficient of `zʲ` in
`exp (-t c z + (t e²/2) z²)`. The sum converges (`summable_coefSU`). The first coefficients agree
with rows 7n and 7z: `coefSU 0 t = φ(t/2)⁻²` (`coefSU_zero`) and `coefSU 2 t = torusCorrection t`
(`coefSU_two`).

**Only even powers of `1/N` occur.** Transposing both diagrams keeps the sizes and reverses the
sign of the total content, and `p_j(-c, e) = (-1)ʲ p_j(c, e)`, so `coefSU (2m + 1) t = 0`
(`coefSU_odd`). Hence the expansion is one in powers of `1/N²`:

* `torusZSU_even_orders`:
  `N^{2h} (torusZSU N t - ∑_{j<h} coefSU (2j) t / N^{2j}) → coefSU (2h) t`;
* `torusZSU_even_bound`:
  `|torusZSU N t - ∑_{j≤h} coefSU (2j) t / N^{2j}| ≤ K / N^{2h+2}` for all `N ≥ 1`;
* `torusZSU_evenExpansion`:
  `N^{2h} (torusZSU N t - ∑_{j≤h} coefSU (2j) t / N^{2j}) → 0`.

The last statement is the predicate `UnsolvedTargets.Infrared.evenExpansion` of the roadmap.

The proof applies the abstract expansion `tendsto_orders` to the summands of row 7z: once
`8(|λ|+|μ|) ≤ N` the weight of a pair of diagrams is exactly
`e^{-t(|λ|+|μ|)/2} exp (-t (c(λ)+c(μ))/N + t (|λ|-|μ|)²/(2N²))`.

What is and is not proved. Migdal's formula and Weyl's classification of the representations
remain inputs, as in rows 7l and 7n: `torusZSU` is the sum over highest weights, not a functional
integral. This is an asymptotic expansion: for each fixed `h` the remainder is `O(N⁻ʰ)`, and
nothing is claimed about convergence of the series in `1/N`. The interpretation of the
coefficients by covering maps of the torus (Gross and Taylor) is not proved here. U(N) is not
treated. This does not prove the open target U28, which concerns Wilson loops of the
four-dimensional theory; it only exhibits a sequence satisfying the predicate `evenExpansion`
that the target uses.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset

/-! ## The coefficients -/

/-- The coefficient of `N⁻ʲ` in the expansion of the SU(N) torus partition function: the sum over
pairs of Young diagrams of `e^{-t(|λ|+|μ|)/2}` times the polynomial `p_j` at the total content
`c(λ) + c(μ)` and the difference of sizes `|λ| - |μ|`. -/
def coefSU (j : ℕ) (t : ℝ) : ℝ :=
  ∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
    orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) j

/-- `coefSU` is the abstract coefficient `orderCoef` for pairs of diagrams. -/
theorem coefSU_eq_orderCoef (j : ℕ) (t : ℝ) :
    coefSU j t = orderCoef t (fun d : Diagram × Diagram => size d.1 + size d.2)
      (fun d => ((content d.1 + content d.2 : ℤ) : ℝ)) (fun d => (size d.1 : ℝ) - size d.2) j :=
  rfl

/-- The sum defining `coefSU j t` converges for `t > 0`. -/
theorem summable_coefSU {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Summable fun d : Diagram × Diagram =>
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) j :=
  summable_orderPoly (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) j

/-! ## The expansion -/

/-- **Every order of the `1/N` expansion.** For `t > 0` and every `h`,
`Nʰ (torusZSU N t - ∑_{j<h} coefSU j t / Nʲ) → coefSU h t`. This is an asymptotic expansion;
nothing is claimed about convergence of the series in `1/N`. -/
theorem torusZSU_orders {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h *
      (torusZSU N t - ∑ j ∈ range h, coefSU j t / (N : ℝ) ^ j)) atTop (𝓝 (coefSU h t)) := by
  have key : Tendsto (fun N : ℕ => (N : ℝ) ^ h *
      (∑' d, summandSU N t d - ∑ j ∈ range h, coefSU j t / (N : ℝ) ^ j)) atTop
      (𝓝 (coefSU h t)) :=
    tendsto_orders (S := fun N d => summandSU N t d)
      (n := fun d : Diagram × Diagram => size d.1 + size d.2)
      (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
      (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
      (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact' h
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [torusZSU_eq hN t]

/-- **The remainder at order `h` is `O(N⁻ʰ)`.** For `t > 0` and every `h` there is a constant `K`
with `|torusZSU N t - ∑_{j<h} coefSU j t / Nʲ| ≤ K / Nʰ` for all `N ≥ 1`. -/
theorem torusZSU_orders_bound {t : ℝ} (ht : 0 < t) (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ∑ j ∈ range h, coefSU j t / (N : ℝ) ^ j| ≤ K / (N : ℝ) ^ h := by
  obtain ⟨K, hK⟩ := exists_orders_bound (S := fun N d => summandSU N t d)
    (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact' h
  refine ⟨K, fun N hN => ?_⟩
  rw [torusZSU_eq hN t]
  exact hK N hN

/-! ## The first coefficients -/

/-- The leading coefficient is the limit of row 7n, `φ(t/2)⁻²`. -/
theorem coefSU_zero {t : ℝ} (ht : 0 < t) : coefSU 0 t = (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  rw [coefSU, ← limit_tsum_eq ht]
  refine tsum_congr fun d => ?_
  rw [orderPoly_zero, mul_one]

/-- The coefficient of `1/N²` is the correction of row 7z. -/
theorem coefSU_two (t : ℝ) : coefSU 2 t = torusCorrection t := by
  rw [torusCorrection_eq, coefSU]
  refine tsum_congr fun d => ?_
  rw [orderPoly_two]

/-! ## Only even powers of `1/N` -/

/-- **Odd orders vanish.** Transposing both diagrams keeps the sizes and reverses the sign of the
total content, and `p_j` is odd in the content for odd `j`. The statement carries no condition on
`t`: `tsum_eq_zero_of_transpose` needs no convergence hypothesis, because Lean gives the value `0`
to a sum that does not converge. The sum converges for `t > 0` (`summable_coefSU`), and only there
does the statement have content. -/
theorem coefSU_odd (m : ℕ) (t : ℝ) : coefSU (2 * m + 1) t = 0 := by
  rw [coefSU]
  refine tsum_eq_zero_of_transpose fun d => ?_
  show Real.exp (-(t / 2 * ((size (transpose d.1) + size (transpose d.2) : ℕ) : ℝ))) *
      orderPoly t ((content (transpose d.1) + content (transpose d.2) : ℤ) : ℝ)
        ((size (transpose d.1) : ℝ) - size (transpose d.2)) (2 * m + 1) =
    -(Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
      orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2)
        (2 * m + 1))
  rw [content_transpose, content_transpose, size_transpose, size_transpose]
  have e : ((-content d.1 + -content d.2 : ℤ) : ℝ) =
      -((content d.1 + content d.2 : ℤ) : ℝ) := by
    rw [← neg_add, Int.cast_neg]
  rw [e, orderPoly_neg, Odd.neg_one_pow (odd_two_mul_add_one m)]
  ring

/-- There is no `1/N` term, as in row 7z. -/
theorem coefSU_one (t : ℝ) : coefSU 1 t = 0 :=
  coefSU_odd 0 t

/-- A sum over `j < 2h` whose odd terms vanish is the sum of its even terms. -/
private theorem sum_range_two_mul {f : ℕ → ℝ} (hf : ∀ m, f (2 * m + 1) = 0) (h : ℕ) :
    ∑ j ∈ range (2 * h), f j = ∑ i ∈ range h, f (2 * i) := by
  induction h with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [Finset.sum_range_succ (fun i => f (2 * i)) k, e, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf k, add_zero]

/-- The same for a sum over `j < 2h + 1`. -/
private theorem sum_range_odd_zero {f : ℕ → ℝ} (hf : ∀ m, f (2 * m + 1) = 0) (h : ℕ) :
    ∑ j ∈ range (2 * h + 1), f j = ∑ i ∈ range (h + 1), f (2 * i) := by
  rw [Finset.sum_range_succ f (2 * h), sum_range_two_mul hf,
    Finset.sum_range_succ (fun i => f (2 * i)) h]

/-- The odd terms of the expansion vanish. -/
private theorem coefSU_odd_div (t : ℝ) (N : ℕ) (m : ℕ) :
    coefSU (2 * m + 1) t / (N : ℝ) ^ (2 * m + 1) = 0 := by
  rw [coefSU_odd, zero_div]

/-- **The expansion in powers of `1/N²`, with its coefficients.** For `t > 0` and every `h`,
`N^{2h} (torusZSU N t - ∑_{j<h} coefSU (2j) t / N^{2j}) → coefSU (2h) t`. -/
theorem torusZSU_even_orders {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) *
      (torusZSU N t - ∑ j ∈ range h, coefSU (2 * j) t / (N : ℝ) ^ (2 * j))) atTop
      (𝓝 (coefSU (2 * h) t)) := by
  refine (torusZSU_orders ht (2 * h)).congr fun N => ?_
  have hs : ∑ j ∈ range (2 * h), coefSU j t / (N : ℝ) ^ j =
      ∑ i ∈ range h, coefSU (2 * i) t / (N : ℝ) ^ (2 * i) :=
    sum_range_two_mul (f := fun j => coefSU j t / (N : ℝ) ^ j) (coefSU_odd_div t N) h
  show (N : ℝ) ^ (2 * h) * (torusZSU N t - ∑ j ∈ range (2 * h), coefSU j t / (N : ℝ) ^ j) =
    (N : ℝ) ^ (2 * h) * (torusZSU N t - ∑ j ∈ range h, coefSU (2 * j) t / (N : ℝ) ^ (2 * j))
  rw [hs]

/-- **The remainder of the expansion in powers of `1/N²`.** For `t > 0` and every `h` there is a
constant `K` with `|torusZSU N t - ∑_{j≤h} coefSU (2j) t / N^{2j}| ≤ K / N^{2h+2}` for all
`N ≥ 1`. -/
theorem torusZSU_even_bound {t : ℝ} (ht : 0 < t) (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ∑ j ∈ range (h + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j)| ≤
        K / (N : ℝ) ^ (2 * h + 2) := by
  obtain ⟨K, hK⟩ := torusZSU_orders_bound ht (2 * (h + 1))
  refine ⟨K, fun N hN => ?_⟩
  have hs : ∑ j ∈ range (2 * (h + 1)), coefSU j t / (N : ℝ) ^ j =
      ∑ i ∈ range (h + 1), coefSU (2 * i) t / (N : ℝ) ^ (2 * i) :=
    sum_range_two_mul (f := fun j => coefSU j t / (N : ℝ) ^ j) (coefSU_odd_div t N) (h + 1)
  have e : 2 * (h + 1) = 2 * h + 2 := by omega
  have hb := hK N hN
  rw [hs, e] at hb
  exact hb

/-- For nonzero `x`, `x^(k+1) · D · x⁻¹ = xᵏ · D`. -/
private theorem pow_succ_mul_mul_inv {x : ℝ} (hx : x ≠ 0) (k : ℕ) (D : ℝ) :
    x ^ (k + 1) * D * x⁻¹ = x ^ k * D := by
  have h : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  rw [pow_succ]
  linear_combination x ^ k * D * h

/-- **The expansion is in powers of `1/N²`.** For `t > 0` the SU(N) torus partition function has
an asymptotic expansion in even powers of `1/N`, with coefficients `coefSU (2j) t`:
`N^{2h} (torusZSU N t - ∑_{j≤h} coefSU (2j) t / N^{2j}) → 0` for every `h`. The predicate
`evenExpansion` is the one the open target U28 uses for Wilson loops of the four-dimensional
theory; that target is not proved here. -/
theorem torusZSU_evenExpansion {t : ℝ} (ht : 0 < t) :
    UnsolvedTargets.Infrared.evenExpansion (fun N => torusZSU N t)
      (fun j => coefSU (2 * j) t) := by
  intro h
  show Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) *
    (torusZSU N t - ∑ j ∈ range (h + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j))) atTop (𝓝 0)
  have key := (torusZSU_orders ht (2 * h + 1)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : ∑ j ∈ range (2 * h + 1), coefSU j t / (N : ℝ) ^ j =
      ∑ i ∈ range (h + 1), coefSU (2 * i) t / (N : ℝ) ^ (2 * i) :=
    sum_range_odd_zero (f := fun j => coefSU j t / (N : ℝ) ^ j) (coefSU_odd_div t N) h
  rw [hs, pow_succ_mul_mul_inv hN0]

end
end Theory.EuclideanWord.Strings
