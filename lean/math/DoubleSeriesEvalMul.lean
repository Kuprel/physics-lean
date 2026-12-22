import math.DoubleSeriesEvalSum

/-!
# Products of convergent double power series

For formal series `U`, `V` that converge on the box `|t| < τ`, `|y| < r` (in the sense of
`DoubleSeries.Converges`), this file proves

* `conv_mul`: the product `U * V` converges on the same box;
* `eval_mul`: at every point of the box the sum of `U * V` is the product of the two sums.

Both are the Cauchy product of two absolutely summable families indexed by `ℕ × ℕ`. The pairs of
index pairs with a given sum are supplied by the local instance `antidiagonalPair`, and
`sum_term_mul` says that the terms of the product are the Cauchy products of the terms of the
factors. Nothing is said about points on the boundary of the box.
-/
namespace Theory.DoubleSeriesEval
noncomputable section
set_option autoImplicit false
open Theory.DoubleSeries

/-- The pairs of index pairs with a given sum: `((i, j), (i', j'))` with `i + i' = m` and
`j + j' = n`. It is used as a local instance, to apply the Cauchy product formula on `ℕ × ℕ`. -/
@[reducible] def antidiagonalPair : Finset.HasAntidiagonal (ℕ × ℕ) where
  antidiagonal s :=
    (Finset.HasAntidiagonal.antidiagonal s.1 ×ˢ Finset.HasAntidiagonal.antidiagonal s.2).map
      (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ).toEmbedding
  mem_antidiagonal {s} {a} := by
    refine Finset.mem_map_equiv.trans (Finset.mem_product.trans ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal]
    show (a.1 + a.2).1 = s.1 ∧ (a.1 + a.2).2 = s.2 ↔ a.1 + a.2 = s
    exact Prod.ext_iff.symm

attribute [local instance] antidiagonalPair

/-- The terms of a product are the Cauchy products of the terms of the two factors. -/
theorem sum_term_mul (U V : Formal) (z : ℝ × ℝ) (s : ℕ × ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s, term U kl.1 z * term V kl.2 z =
      term (U * V) s z := by
  have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal s.1,
      ∀ q ∈ Finset.HasAntidiagonal.antidiagonal s.2,
      term U (p.1, q.1) z * term V (p.2, q.2) z =
        coeff₂ U p.1 q.1 * coeff₂ V p.2 q.2 * z.1 ^ s.1 * z.2 ^ s.2 := by
    intro p hp q hq
    have hp' : p.1 + p.2 = s.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hq' : q.1 + q.2 = s.2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [← hp', ← hq', pow_add, pow_add]
    simp only [term]
    ring
  calc ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s, term U kl.1 z * term V kl.2 z
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s.1,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s.2,
            term U (p.1, q.1) z * term V (p.2, q.2) z := by
        show ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal s.1 ×ˢ
            Finset.HasAntidiagonal.antidiagonal s.2).map
              (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ).toEmbedding,
            term U kl.1 z * term V kl.2 z = _
        rw [Finset.sum_map]
        exact Finset.sum_product _ _ _
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s.1,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s.2,
            coeff₂ U p.1 q.1 * coeff₂ V p.2 q.2 * z.1 ^ s.1 * z.2 ^ s.2 :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => key p hp q hq
    _ = term (U * V) s z := by
        simp only [term, AdSSeries.coeff₂_mul, Finset.sum_mul]

/-- A product of series that converge on a box converges on it. -/
theorem conv_mul {U V : Formal} {τ r : ℝ} (hU : Converges U τ r) (hV : Converges V τ r) :
    Converges (U * V) τ r := by
  intro τ' r' h0 h1 h2 h3
  have a0 : |τ'| < τ := by rwa [abs_of_nonneg h0]
  have a2 : |r'| < r := by rwa [abs_of_nonneg h2]
  have hsU := summable_abs_term hU (z := (τ', r')) a0 a2
  have hsV := summable_abs_term hV (z := (τ', r')) a0 a2
  have hs : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      |term U x.1 (τ', r')| * |term V x.2 (τ', r')| :=
    Summable.mul_of_nonneg hsU hsV (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  refine ⟨∑' x : (ℕ × ℕ) × (ℕ × ℕ), |term U x.1 (τ', r')| * |term V x.2 (τ', r')|,
    fun m n => ?_⟩
  calc |coeff₂ (U * V) m n| * τ' ^ m * r' ^ n
      = |term (U * V) (m, n) (τ', r')| := by
        show _ = |coeff₂ (U * V) m n * τ' ^ m * r' ^ n|
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg h0, abs_of_nonneg h2]
    _ = |∑ kl ∈ Finset.HasAntidiagonal.antidiagonal ((m, n) : ℕ × ℕ),
          term U kl.1 (τ', r') * term V kl.2 (τ', r')| := by
        rw [sum_term_mul]
    _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal ((m, n) : ℕ × ℕ),
          |term U kl.1 (τ', r')| * |term V kl.2 (τ', r')| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun kl _ => abs_mul _ _))
    _ ≤ ∑' x : (ℕ × ℕ) × (ℕ × ℕ), |term U x.1 (τ', r')| * |term V x.2 (τ', r')| :=
        hs.sum_le_tsum _ fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The sum is multiplicative at the points of a box where both series converge. -/
theorem eval_mul {U V : Formal} {τ r : ℝ} (hU : Converges U τ r) (hV : Converges V τ r)
    {z : ℝ × ℝ} (h1 : |z.1| < τ) (h2 : |z.2| < r) :
    eval (U * V) z = eval U z * eval V z := by
  have nU : Summable fun p : ℕ × ℕ => ‖term U p z‖ := summable_abs_term hU h1 h2
  have nV : Summable fun p : ℕ × ℕ => ‖term V p z‖ := summable_abs_term hV h1 h2
  have hmul := (summable_term hU h1 h2).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_term hV h1 h2) (summable_mul_of_summable_norm nU nV)
  rw [eval_eq_tsum U, eval_eq_tsum V, eval_eq_tsum (U * V), hmul]
  exact tsum_congr fun s => (sum_term_mul U V z s).symm

end
end Theory.DoubleSeriesEval
