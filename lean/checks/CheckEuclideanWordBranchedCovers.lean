import math.EuclideanWordBranchedCovers
import math.EuclideanWordBranchedCoversSeries

/-!
# Checks for the count of branched covers of the torus

The examples restate the count `coverCount n k = n! · ∑_δ c(δ)^k`, once with the definition of
`coverCount` written out, the corollaries (the second moment of the content, no branch points,
an odd number of branch points, two sheets, no sheets), the four ingredients of the proof, and the
generating functions with the use in the `1/N²` coefficient of the torus partition function. The
axiom reports cover the count, its corollaries and its ingredients. They use full names, because
`independent` is also the name of an unrelated theorem in the namespace `Theory.EuclideanWord`.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Hurwitz
open Equiv Finset

/-- **The count of branched covers of the torus**, for all `n` and `k`. -/
example (n k : ℕ) :
    (coverCount n k : ℤ) = (n.factorial : ℤ) * ∑ δ ∈ diagrams n, Strings.content δ ^ k :=
  coverCount_eq n k

/-- What is counted: the tuples `(a, b, τ₀, …, τ_{k-1})` of two permutations of `n` sheets and
`k` transpositions with `a b a⁻¹ b⁻¹ τ₀ ⋯ τ_{k-1} = 1`. -/
example (n k : ℕ) :
    coverCount n k =
      ((univ ×ˢ univ ×ˢ Fintype.piFinset fun _ : Fin k => swaps n).filter
        fun p : Perm (Fin n) × Perm (Fin n) × (Fin k → Perm (Fin n)) =>
          p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹ * (List.ofFn p.2.2).prod = 1).card :=
  rfl

/-- The set of transpositions, and the set of Young diagrams with `n` boxes. -/
example {n : ℕ} {τ : Perm (Fin n)} : τ ∈ swaps n ↔ τ.IsSwap :=
  mem_swaps

example {n : ℕ} {δ : Strings.Diagram} : δ ∈ diagrams n ↔ Strings.size δ = n :=
  mem_diagrams

/-- The same count with rational values. -/
example (n k : ℕ) :
    (coverCount n k : ℚ) =
      (n.factorial : ℚ) * ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  coverCount_eq_rat n k

/-- **The second moment of the content**, the sum that enters the `1/N²` coefficient. -/
example (n : ℕ) :
    ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ 2 = (coverCount n 2 : ℚ) / (n.factorial : ℚ) :=
  sum_content_sq n

/-- `n!` divides the count. -/
example (n k : ℕ) : n.factorial ∣ coverCount n k :=
  factorial_dvd_coverCount n k

/-- **No branch points**: `n!` times the number of diagrams with `n` boxes. -/
example (n : ℕ) : coverCount n 0 = n.factorial * (diagrams n).card :=
  coverCount_zero n

/-- The commuting pairs of permutations number `n!` times the number of partitions of `n`. -/
example (n : ℕ) :
    Nat.card {p : Perm (Fin n) × Perm (Fin n) // Commute p.1 p.2} =
      n.factorial * Fintype.card (Nat.Partition n) := by
  rw [card_commute_eq_factorial_mul_card_diagrams, card_diagrams_eq_card_partition]

/-- **An odd number of branch points**: no covers. -/
example (n : ℕ) {k : ℕ} (hk : Odd k) : coverCount n k = 0 :=
  coverCount_odd n hk

example (n : ℕ) : coverCount n 1 = 0 :=
  coverCount_odd n odd_one

/-- **Two sheets**: `2 (1 + (-1)^k)`. -/
example (k : ℕ) : (coverCount 2 k : ℤ) = 2 * (1 + (-1) ^ k) :=
  coverCount_two k

/-- Two sheets and two branch points: four tuples, `a` and `b` arbitrary and `τ₀ = τ₁`. -/
example : coverCount 2 2 = 4 := by
  have h := coverCount_two 2
  norm_num at h
  exact_mod_cast h

/-- The two diagrams with two boxes and their contents. -/
example : diagrams 2 = {Finsupp.single 0 2, Finsupp.single 1 1} :=
  BranchedCovers.diagrams_two

example : Strings.content (Finsupp.single 0 2) = 1 ∧ Strings.content (Finsupp.single 1 1) = -1 :=
  ⟨BranchedCovers.content_row_two, BranchedCovers.content_column_two⟩

/-- **No sheets**: one empty cover without branch points, none with branch points. -/
example (k : ℕ) : (coverCount 0 k : ℤ) = 0 ^ k :=
  coverCount_no_sheets k

/-- The four ingredients: the count as a trace, the cut-and-join identity, the independence of
the products of power sums, and the trace as a sum over diagrams. -/
example (n k : ℕ) :
    (coverCount n k : ℚ) =
      (n.factorial : ℚ) * LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) :=
  coverCount_eq_trace n k

example (n : ℕ) : CutJoin n n :=
  cutJoin n n

example (n : ℕ) : Independent n :=
  Hurwitz.independent n

example (n k : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  trace_swapOpClass_pow n k hcj hind

/-- The trace formula with its two hypotheses discharged. -/
example (n k : ℕ) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  trace_swapOpClass_pow n k (cutJoin n n) (Hurwitz.independent n)

/-- **The generating function**, with its convergence. -/
example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑' δ : Strings.Diagram, q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k =
      ∑' n : ℕ, q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ) :=
  tsum_content_pow hq0 hq1 k

example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun δ : Strings.Diagram => q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k :=
  summable_content_pow hq0 hq1 k

example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n : ℕ => q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ) :=
  summable_coverCount hq0 hq1 k

/-- At `q = 1/2` with two branch points. -/
example :
    ∑' δ : Strings.Diagram, (1 / 2 : ℝ) ^ Strings.size δ * (Strings.content δ : ℝ) ^ 2 =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (coverCount n 2 : ℝ) / (n.factorial : ℝ) :=
  tsum_content_pow (by norm_num) (by norm_num) 2

/-- **The `1/N²` coefficient** of Migdal's SU(N) torus partition function through the covers with
two branch points. -/
example {t : ℝ} (ht : 0 < t) :
    Strings.torusCorrection t =
      t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
          (∑' n : ℕ, Real.exp (-(t / 2)) ^ n * (coverCount n 2 : ℝ) / (n.factorial : ℝ)) +
        t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
            Real.exp (-(t / 2)) ^ (n : ℕ) :=
  torusCorrection_eq_covers ht

/-- **The `1/N²` term** of the SU(N) torus partition function with the counts of covers. -/
example {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ 2 *
        (Strings.torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2))
      Filter.atTop
      (nhds (t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
          (∑' n : ℕ, Real.exp (-(t / 2)) ^ n * (coverCount n 2 : ℝ) / (n.factorial : ℝ)) +
        t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
            Real.exp (-(t / 2)) ^ (n : ℕ))) :=
  torusZSU_second_order_covers ht

/-- **The sum over the number of branch points** at a fixed number of sheets. -/
example (n : ℕ) (z : ℝ) :
    HasSum
      (fun k : ℕ => (coverCount n k : ℝ) / (n.factorial : ℝ) * (z ^ k / (k.factorial : ℝ)))
      (∑ δ ∈ diagrams n, Real.exp (z * (Strings.content δ : ℝ))) :=
  hasSum_coverCount_branch n z

example (n : ℕ) (z : ℝ) :
    ∑' k : ℕ, (coverCount n k : ℝ) / (n.factorial : ℝ) * (z ^ k / (k.factorial : ℝ)) =
      ∑ δ ∈ diagrams n, Real.exp (z * (Strings.content δ : ℝ)) :=
  tsum_coverCount_branch n z

#print axioms Theory.EuclideanWord.Hurwitz.coverCount_eq
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_eq_rat
#print axioms Theory.EuclideanWord.Hurwitz.sum_content_pow
#print axioms Theory.EuclideanWord.Hurwitz.sum_content_sq
#print axioms Theory.EuclideanWord.Hurwitz.factorial_dvd_coverCount
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_zero
#print axioms Theory.EuclideanWord.Hurwitz.card_commute_eq_factorial_mul_card_diagrams
#print axioms Theory.EuclideanWord.Hurwitz.card_diagrams_eq_card_partition
#print axioms Theory.EuclideanWord.Hurwitz.sum_content_pow_odd
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_odd
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_two
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_no_sheets
#print axioms Theory.EuclideanWord.Hurwitz.BranchedCovers.diagrams_two
#print axioms Theory.EuclideanWord.Hurwitz.cutJoin
#print axioms Theory.EuclideanWord.Hurwitz.independent
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_eq_trace
#print axioms Theory.EuclideanWord.Hurwitz.trace_swapOpClass_pow
#print axioms Theory.EuclideanWord.Hurwitz.Spectrum.trace_swapOpClass_pow
#print axioms Theory.EuclideanWord.Hurwitz.coverCount_eq_real
#print axioms Theory.EuclideanWord.Hurwitz.summable_content_pow
#print axioms Theory.EuclideanWord.Hurwitz.hasSum_coverCount
#print axioms Theory.EuclideanWord.Hurwitz.summable_coverCount
#print axioms Theory.EuclideanWord.Hurwitz.tsum_content_pow
#print axioms Theory.EuclideanWord.Hurwitz.torusCorrection_eq_covers
#print axioms Theory.EuclideanWord.Hurwitz.torusZSU_second_order_covers
#print axioms Theory.EuclideanWord.Hurwitz.hasSum_coverCount_branch
#print axioms Theory.EuclideanWord.Hurwitz.tsum_coverCount_branch
