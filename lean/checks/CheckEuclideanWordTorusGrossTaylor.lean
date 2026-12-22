import math.EuclideanWordTorusGrossTaylor

/-!
# Checks for the `1/N` expansion of the SU(N) torus partition function through counts of covers

The examples restate the two definitions with everything written out (the weight
`coverCount n k / n!` with the count of tuples of permutations, and the coefficient at fixed sheet
numbers), the sums over the diagrams of given sizes, the coefficient `coefSU j t` as a sum over
pairs of sheet numbers, the expansion of the partition function with these coefficients, and the
orders `0` and `2`. The axiom reports cover the main results.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology Finset Equiv
open scoped Nat

/-- The weight is the number of tuples `(a, b, τ₀, …, τ_{k-1})` of two permutations of `n` sheets
and `k` transpositions with `a b a⁻¹ b⁻¹ τ₀ ⋯ τ_{k-1} = 1`, divided by `n!`. -/
example (n k : ℕ) :
    branchedWeight n k =
      (((univ ×ˢ univ ×ˢ Fintype.piFinset fun _ : Fin k => Hurwitz.swaps n).filter
        fun p : Perm (Fin n) × Perm (Fin n) × (Fin k → Perm (Fin n)) =>
          p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹ * (List.ofFn p.2.2).prod = 1).card : ℝ) /
        (n.factorial : ℝ) :=
  rfl

/-- The coefficient at fixed sheet numbers, written out. -/
example (t : ℝ) (j n m : ℕ) :
    sheetCoef t j n m =
      ∑ l ∈ range (j / 2 + 1),
        (t * ((n : ℝ) - m) ^ 2 / 2) ^ l / l ! * ((-t) ^ (j - 2 * l) / (j - 2 * l)!) *
          ∑ i ∈ range (j - 2 * l + 1),
            ((j - 2 * l).choose i : ℝ) * branchedWeight n i *
              branchedWeight m (j - 2 * l - i) :=
  rfl

/-- The sum of the `k`-th powers of the contents of the diagrams with `n` boxes. -/
example (n k : ℕ) : ∑ δ ∈ Hurwitz.diagrams n, (content δ : ℝ) ^ k = branchedWeight n k :=
  sum_content_pow_real n k

/-- Powers of the total content of a pair of diagrams with `n` and `m` boxes. -/
example (n m k : ℕ) :
    ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
        ((content δ + content δ' : ℤ) : ℝ) ^ k =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * branchedWeight n i * branchedWeight m (k - i) :=
  sum_pair_content_pow n m k

/-- The polynomial of the expansion summed over the pairs of diagrams with `n` and `m` boxes. -/
example (t : ℝ) (j n m : ℕ) :
    ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
        orderPoly t ((content δ + content δ' : ℤ) : ℝ) ((n : ℝ) - m) j = sheetCoef t j n m :=
  sum_pair_orderPoly t j n m

/-- **Every coefficient as a convergent sum over pairs of sheet numbers.** -/
example {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasSum (fun p : ℕ × ℕ => Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2)
      (coefSU j t) :=
  hasSum_coefSU_covers ht j

/-- **The Gross–Taylor form of the coefficients**, with `coefSU` written out as the sum over
pairs of Young diagrams. -/
example {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((size d.1 : ℝ) - size d.2) j =
      ∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
  coefSU_eq_covers ht j

/-- **The expansion to every order with these coefficients.** -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h *
      (torusZSU N t - ∑ j ∈ range h,
        (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2) /
          (N : ℝ) ^ j)) atTop
      (𝓝 (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t h p.1 p.2)) :=
  torusZSU_orders_covers ht h

/-- **The expansion in powers of `1/N²` with these coefficients.** -/
example {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) *
      (torusZSU N t - ∑ j ∈ range (h + 1),
        (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t (2 * j) p.1 p.2) /
          (N : ℝ) ^ (2 * j))) atTop (𝓝 0) :=
  torusZSU_evenExpansion_covers ht h

/-- The same as the predicate `evenExpansion` of the roadmap. -/
example {t : ℝ} (ht : 0 < t) :
    UnsolvedTargets.Infrared.evenExpansion (fun N => torusZSU N t)
      (fun j => ∑' p : ℕ × ℕ,
        Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t (2 * j) p.1 p.2) :=
  fun h => torusZSU_evenExpansion_covers ht h

/-- Order `0`: the numbers of Young diagrams with `n` and with `m` boxes. -/
example (t : ℝ) (n m : ℕ) :
    sheetCoef t 0 n m = branchedWeight n 0 * branchedWeight m 0 ∧
      sheetCoef t 0 n m = ((Hurwitz.diagrams n).card : ℝ) * ((Hurwitz.diagrams m).card : ℝ) :=
  ⟨sheetCoef_zero t n m, sheetCoef_zero_card t n m⟩

/-- Order `2`. -/
example (t : ℝ) (n m : ℕ) :
    sheetCoef t 2 n m =
      t ^ 2 / 2 * (branchedWeight n 2 * branchedWeight m 0 +
          2 * branchedWeight n 1 * branchedWeight m 1 +
          branchedWeight n 0 * branchedWeight m 2) +
        t * ((n : ℝ) - m) ^ 2 / 2 * (branchedWeight n 0 * branchedWeight m 0) :=
  sheetCoef_two t n m

/-- Odd orders vanish at every pair of sheet numbers. -/
example (t : ℝ) {j : ℕ} (hj : Odd j) (n m : ℕ) : sheetCoef t j n m = 0 :=
  sheetCoef_odd t hj n m

#print axioms Theory.EuclideanWord.Strings.sum_content_pow_real
#print axioms Theory.EuclideanWord.Strings.sum_pair_content_pow
#print axioms Theory.EuclideanWord.Strings.sum_pair_orderPoly
#print axioms Theory.EuclideanWord.Strings.tsum_sizePair_fibre
#print axioms Theory.EuclideanWord.Strings.hasSum_coefSU_covers
#print axioms Theory.EuclideanWord.Strings.summable_sheetCoef
#print axioms Theory.EuclideanWord.Strings.coefSU_eq_covers
#print axioms Theory.EuclideanWord.Strings.torusZSU_orders_covers
#print axioms Theory.EuclideanWord.Strings.torusZSU_even_bound_covers
#print axioms Theory.EuclideanWord.Strings.torusZSU_evenExpansion_covers
#print axioms Theory.EuclideanWord.Strings.branchedWeight_zero
#print axioms Theory.EuclideanWord.Strings.branchedWeight_odd
#print axioms Theory.EuclideanWord.Strings.sheetCoef_zero
#print axioms Theory.EuclideanWord.Strings.sheetCoef_zero_card
#print axioms Theory.EuclideanWord.Strings.sheetCoef_two
#print axioms Theory.EuclideanWord.Strings.sheetCoef_odd
