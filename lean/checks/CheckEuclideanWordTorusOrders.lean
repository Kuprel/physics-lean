import math.EuclideanWordTorusSeries

/-!
# Checks for all orders of the `1/N` expansion of SU(N) gauge theory on a torus

The examples evaluate the first coefficient polynomials, restate their parity, their series and
their Taylor property, restate the abstract expansion with its hypotheses written out, and restate
the results for the SU(N) torus partition function: the limit at every order, the bound on the
remainder, the agreement of the first coefficients with rows 7n and 7z, the vanishing of the odd
coefficients and the expansion in powers of `1/N²`. The axiom reports cover the main results.

Migdal's formula and Weyl's classification remain inputs, as in rows 7l and 7n. The expansion is
asymptotic; nothing is claimed about convergence of the series in `1/N`. The interpretation of the
coefficients by covering maps is not proved here (`EuclideanWordTorusGrossTaylor` writes them
through counts of tuples of permutations), U(N) is not treated, and the open target U28, which
concerns Wilson loops of the four-dimensional theory, is not proved.
-/

open Theory.EuclideanWord.Strings
open Filter Topology

/-- The first three coefficient polynomials. -/
example (t c e : ℝ) : orderPoly t c e 0 = 1 ∧ orderPoly t c e 1 = -(t * c) ∧
    orderPoly t c e 2 = t ^ 2 * c ^ 2 / 2 + t * e ^ 2 / 2 :=
  ⟨orderPoly_zero t c e, orderPoly_one t c e, orderPoly_two t c e⟩

/-- The coefficient polynomial of order three, written out. -/
example (t c e : ℝ) : orderPoly t c e 3 = -(t * c) ^ 3 / 6 - t * c * (t * e ^ 2 / 2) := by
  have h : orderPoly t c e 3 = (-(t * c)) ^ 3 / 6 + -(t * c) * (t * e ^ 2 / 2) := by
    have h3 : (3 : ℕ) / 2 + 1 = 2 := rfl
    rw [orderPoly, h3, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [h]
  ring

/-- Reversing the sign of the content multiplies the polynomial of order `j` by `(-1)ʲ`. -/
example (t c e : ℝ) (j : ℕ) : orderPoly t (-c) e j = (-1) ^ j * orderPoly t c e j :=
  orderPoly_neg t c e j

/-- The polynomials are the Taylor coefficients of `exp (-(t c) z + (t e²/2) z²)`: the truncation
at order `h` has an error of order `zʰ`, for `0 ≤ z ≤ 1`. -/
example (t c e : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : ℕ) :
    |Real.exp (-(t * c) * z + t * e ^ 2 / 2 * z ^ 2) -
        ∑ j ∈ Finset.range h, orderPoly t c e j * z ^ j| ≤
      z ^ h * ((|-(t * c)| ^ h + |t * e ^ 2 / 2| ^ h) *
          Real.exp (|-(t * c)| * z + |t * e ^ 2 / 2| * z ^ 2) +
        (∑ i ∈ Finset.range h, |-(t * c)| ^ i / (i.factorial : ℝ)) *
          ∑ l ∈ Finset.range h, |t * e ^ 2 / 2| ^ l / (l.factorial : ℝ)) :=
  abs_exp_sub_orderPoly_le t c e hz0 hz1 h

/-- The polynomials are the coefficients of the series of `exp (-(t c) z + (t e²/2) z²)`, for
every real `z`. -/
example (t c e z : ℝ) :
    HasSum (fun j : ℕ => orderPoly t c e j * z ^ j)
      (Real.exp (-(t * c) * z + t * e ^ 2 / 2 * z ^ 2)) :=
  hasSum_orderPoly t c e z

/-- At `z = 1/N` the series sums to the factor in the weight of a pair of diagrams. -/
example (t c e : ℝ) (N : ℕ) :
    ∑' j : ℕ, orderPoly t c e j / (N : ℝ) ^ j =
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2) :=
  (hasSum_orderPoly_div t c e N).tsum_eq

/-- **The abstract expansion**, with its hypotheses and its coefficients written out. -/
example {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ} (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h * (∑' d, S N d - ∑ j ∈ Finset.range h,
      (∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j) / (N : ℝ) ^ j)) atTop
      (𝓝 (∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) h)) :=
  tendsto_orders ht hC hD hsum hle heq h

/-- The sums defining the abstract coefficients converge. -/
example {β : Type*} {n : β → ℕ} {C D : β → ℝ} {t : ℝ} (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d))) (j : ℕ) :
    Summable fun d => Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j :=
  summable_orderPoly ht hC hD hsum j

/-- The remainder of the abstract expansion at order `h` is `O(N⁻ʰ)`, uniformly in `N ≥ 1`. -/
example {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ} (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → |∑' d, S N d - ∑ j ∈ Finset.range h,
      (∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j) / (N : ℝ) ^ j| ≤
        K / (N : ℝ) ^ h :=
  exists_orders_bound ht hC hD hsum hle heq h

/-- The same bound with its constant written out; `orderCoef t n C D j` is the coefficient
`∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j` of the examples above. -/
example {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ} (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |∑' d, S N d - ∑ j ∈ Finset.range h, orderCoef t n C D j / (N : ℝ) ^ j| ≤
      (∑' d, (8 ^ h * (2 + (h : ℝ) ^ 2) * (1 + t) ^ (2 * h)) *
        ((1 + (n d : ℝ)) ^ (5 * h) * Real.exp (-(t / 4 * n d)))) / (N : ℝ) ^ h :=
  abs_orders_remainder_le ht hC hD hsum hle heq h hN

/-- **Every order for SU(N) on a torus**, with the coefficients written out. -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h * (torusZSU N t - ∑ j ∈ Finset.range h,
      (∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) j) /
          (N : ℝ) ^ j)) atTop
      (𝓝 (∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) h)) :=
  torusZSU_orders ht h

/-- The remainder at order `h` is `O(N⁻ʰ)`. -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ∑ j ∈ Finset.range h, coefSU j t / (N : ℝ) ^ j| ≤ K / (N : ℝ) ^ h :=
  torusZSU_orders_bound ht h

/-- The sum defining each coefficient converges. -/
example {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Summable fun d : Diagram × Diagram =>
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) j :=
  summable_coefSU ht j

/-- The coefficients of orders zero and two are those of rows 7n and 7z. -/
example {t : ℝ} (ht : 0 < t) : coefSU 0 t = (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 ∧
    coefSU 2 t = torusCorrection t :=
  ⟨coefSU_zero ht, coefSU_two t⟩

/-- **Odd orders vanish.** -/
example (m : ℕ) (t : ℝ) : coefSU (2 * m + 1) t = 0 :=
  coefSU_odd m t

/-- Order one: no `1/N` term, as in row 7z. -/
example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * (torusZSU N t - ∑ j ∈ Finset.range 1,
      coefSU j t / (N : ℝ) ^ j)) atTop (𝓝 0) := by
  have h := torusZSU_orders ht 1
  rwa [coefSU_one] at h

/-- Order two recovers the statement of row 7z, `N² (Z_N - φ(t/2)⁻²) → torusCorrection t`, from
the expansion to every order and the values of the first three coefficients. -/
example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ =>
        (N : ℝ) ^ 2 * (torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2)) atTop
      (𝓝 (torusCorrection t)) := by
  have h := torusZSU_orders ht 2
  rw [coefSU_two] at h
  refine h.congr' ?_
  filter_upwards with N
  rw [Finset.sum_range_succ, Finset.sum_range_one, coefSU_zero ht, coefSU_one, pow_zero, div_one,
    zero_div, add_zero]

/-- **The expansion in powers of `1/N²`, with its coefficients.** -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) * (torusZSU N t -
      ∑ j ∈ Finset.range h, coefSU (2 * j) t / (N : ℝ) ^ (2 * j))) atTop
      (𝓝 (coefSU (2 * h) t)) :=
  torusZSU_even_orders ht h

/-- The remainder after the term in `N^{-2h}` is `O(N^{-2h-2})`. -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ∑ j ∈ Finset.range (h + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j)| ≤
        K / (N : ℝ) ^ (2 * h + 2) :=
  torusZSU_even_bound ht h

/-- Rows 7n and 7z with a rate: `Z_N = φ(t/2)⁻² + torusCorrection t / N² + O(N⁻⁴)`. -/
example {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ((Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 +
        torusCorrection t / (N : ℝ) ^ 2)| ≤ K / (N : ℝ) ^ 4 := by
  obtain ⟨K, hK⟩ := torusZSU_even_bound ht 1
  refine ⟨K, fun N hN => ?_⟩
  have hs : ∑ j ∈ Finset.range (1 + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j) =
      (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 + torusCorrection t / (N : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_zero, coefSU_zero ht, pow_zero, div_one,
      mul_one, coefSU_two]
  rw [← hs]
  exact hK N hN

/-- **The expansion in powers of `1/N²`**, with the predicate written out. -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) * (torusZSU N t -
      ∑ j ∈ Finset.range (h + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j))) atTop (𝓝 0) :=
  torusZSU_evenExpansion ht h

/-- The same statement as the roadmap's predicate. -/
example {t : ℝ} (ht : 0 < t) :
    UnsolvedTargets.Infrared.evenExpansion (fun N => torusZSU N t) (fun j => coefSU (2 * j) t) :=
  torusZSU_evenExpansion ht

/-- At `t = 1`: the expansion in powers of `1/N²`. -/
example : UnsolvedTargets.Infrared.evenExpansion (fun N => torusZSU N 1)
    (fun j => coefSU (2 * j) 1) :=
  torusZSU_evenExpansion one_pos

#print axioms orderPoly_neg
#print axioms hasSum_orderPoly
#print axioms hasSum_orderPoly_div
#print axioms abs_exp_sub_orderPoly_le
#print axioms summable_of_weight_bound
#print axioms summable_orderPoly
#print axioms abs_orders_remainder_le
#print axioms exists_orders_bound
#print axioms tendsto_orders
#print axioms summable_coefSU
#print axioms torusZSU_orders
#print axioms torusZSU_orders_bound
#print axioms coefSU_zero
#print axioms coefSU_two
#print axioms coefSU_odd
#print axioms coefSU_one
#print axioms torusZSU_even_orders
#print axioms torusZSU_even_bound
#print axioms torusZSU_evenExpansion
