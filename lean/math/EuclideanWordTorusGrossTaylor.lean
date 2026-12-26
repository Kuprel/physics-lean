import math.EuclideanWordBranchedCovers
import math.EuclideanWordTorusSeries

/-!
# The `1/N` expansion of the SU(N) torus partition function through counts of branched covers

`EuclideanWordTorusSeries` expands Migdal's partition function of SU(N) on a torus to every order
in `1/N`, with coefficients `coefSU j t` that are sums over pairs of Young diagrams.
`EuclideanWordBranchedCovers` counts the tuples `(a, b, τ₁, …, τₖ)` of two permutations of `n`
sheets and `k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`: their number `coverCount n k` is
`n!` times the sum of `c(δ)^k` over the diagrams `δ` with `n` boxes, `c` the content. This file
puts the two together. Write

  `branchedWeight n k = coverCount n k / n!`,

the number of covers of the torus with `n` sheets and `k` simple branch points, each counted with
weight one over the number of its automorphisms (as far as this library goes, it is a count of
tuples of permutations divided by `n!`). For `t > 0` and every `j`,

  `coefSU j t = ∑_{n,m} e^{-t(n+m)/2} · sheetCoef t j n m`        (`coefSU_eq_covers`),

  `sheetCoef t j n m = ∑_{2l ≤ j} (t (n-m)²/2)^l / l! · (-t)^k / k! ·
      ∑_{i ≤ k} (k choose i) · branchedWeight n i · branchedWeight m (k - i)`,   `k = j - 2l`.

The sum over the pairs of sheet numbers `(n, m)` converges (`hasSum_coefSU_covers`), and
`sheetCoef` is a finite sum. This is the form Gross and Taylor gave to the `1/N` expansion of
two-dimensional Yang–Mills theory on the torus: each coefficient is a sum over pairs of covers,
one for each orientation, with `n` and `m` sheets and with `i` and `k - i` simple branch points,
and with `l` further insertions, each weighted by `t (n-m)²/2`.

Steps and restatements:

* `sum_pair_content_pow`: the sum of `(c(δ) + c(δ'))^k` over the diagrams `δ` with `n` boxes and
  `δ'` with `m` boxes is `∑_{i ≤ k} (k choose i) · branchedWeight n i · branchedWeight m (k - i)`
  (the binomial theorem and the count of covers);
* `sum_pair_orderPoly`: the sum of `orderPoly t (c(δ) + c(δ')) (n - m) j` over the same pairs is
  `sheetCoef t j n m`;
* `torusZSU_orders_covers`, `torusZSU_even_bound_covers`, `torusZSU_evenExpansion_covers`: the
  expansion of `torusZSU N t` of `EuclideanWordTorusSeries` with the coefficients written through
  `sheetCoef`;
* `sheetCoef_zero`, `sheetCoef_two`: the orders `0` and `2`; `sheetCoef_odd`: `sheetCoef t j n m`
  vanishes for odd `j`, because there is no tuple with an odd number of transpositions.

What is proved is an identity between the coefficients `coefSU`, defined from Migdal's formula,
and counts of tuples of permutations. Not proved: that Migdal's formula is the partition function
of the gauge theory; any statement about covering surfaces themselves beyond the count of tuples
of permutations (the bridge from tuples to covering maps is in the library only for unbranched
covers); a geometric reading of the factor `(n - m)²`; the count of connected covers (the free
energy); U(N); convergence of the series in `1/N`.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat

/-! ## The weights and the coefficient at fixed sheet numbers -/

/-- The number of tuples `(a, b, τ₁, …, τₖ)` of two permutations of `n` sheets and `k`
transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`, divided by `n!`: the number of covers of the torus
with `n` sheets and `k` simple branch points, each counted with weight one over the number of its
automorphisms. -/
def branchedWeight (n k : ℕ) : ℝ := (Hurwitz.coverCount n k : ℝ) / (n.factorial : ℝ)

/-- The coefficient of `N⁻ʲ` at fixed sheet numbers `n` and `m`: the sum over `l` with `2 l ≤ j`,
with `k = j - 2 l`, of `(t (n-m)²/2)^l / l! · (-t)^k / k!` times
`∑_{i ≤ k} (k choose i) · branchedWeight n i · branchedWeight m (k - i)`. -/
def sheetCoef (t : ℝ) (j n m : ℕ) : ℝ :=
  ∑ l ∈ range (j / 2 + 1),
    (t * ((n : ℝ) - m) ^ 2 / 2) ^ l / l ! * ((-t) ^ (j - 2 * l) / (j - 2 * l)!) *
      ∑ i ∈ range (j - 2 * l + 1),
        ((j - 2 * l).choose i : ℝ) * branchedWeight n i * branchedWeight m (j - 2 * l - i)

/-- The pair of the numbers of boxes of a pair of diagrams. -/
def sizePair (d : Diagram × Diagram) : ℕ × ℕ := (size d.1, size d.2)

/-! ## Sums over the diagrams of given sizes -/

/-- The sum of `c(δ)^k` over the diagrams with `n` boxes is `branchedWeight n k`
(`Hurwitz.coverCount_eq`, with real values). -/
theorem sum_content_pow_real (n k : ℕ) :
    ∑ δ ∈ Hurwitz.diagrams n, (content δ : ℝ) ^ k = branchedWeight n k := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Hurwitz.coverCount_eq n k)
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_sum, Int.cast_pow] at h
  rw [branchedWeight, h, mul_div_cancel_left₀ _ hn]

/-- Three finite sums, the innermost moved to the front. -/
private theorem sum_sum_sum_comm {α β : Type} (s : Finset α) (u : Finset β) (r : Finset ℕ)
    (F : α → β → ℕ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ u, ∑ i ∈ r, F a b i = ∑ i ∈ r, ∑ a ∈ s, ∑ b ∈ u, F a b i :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **Powers of the total content of a pair of diagrams.** The sum of `(c(δ) + c(δ'))^k` over the
diagrams `δ` with `n` boxes and `δ'` with `m` boxes is the sum over `i ≤ k` of `(k choose i)`
times the weighted numbers of covers with `n` sheets and `i` branch points and with `m` sheets and
`k - i` branch points. -/
theorem sum_pair_content_pow (n m k : ℕ) :
    ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
        ((content δ + content δ' : ℤ) : ℝ) ^ k =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * branchedWeight n i * branchedWeight m (k - i) := by
  have h1 : ∀ δ δ' : Diagram, ((content δ + content δ' : ℤ) : ℝ) ^ k =
      ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((content δ : ℝ) ^ i * (content δ' : ℝ) ^ (k - i)) := by
    intro δ δ'
    rw [Int.cast_add, add_pow]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ i : ℕ, ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
      (k.choose i : ℝ) * ((content δ : ℝ) ^ i * (content δ' : ℝ) ^ (k - i)) =
        (k.choose i : ℝ) * branchedWeight n i * branchedWeight m (k - i) := by
    intro i
    rw [mul_assoc, ← sum_content_pow_real n i, ← sum_content_pow_real m (k - i),
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
  calc ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
        ((content δ + content δ' : ℤ) : ℝ) ^ k
      = ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m, ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((content δ : ℝ) ^ i * (content δ' : ℝ) ^ (k - i)) :=
        Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => h1 δ δ'
    _ = ∑ i ∈ range (k + 1), ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
          (k.choose i : ℝ) * ((content δ : ℝ) ^ i * (content δ' : ℝ) ^ (k - i)) :=
        sum_sum_sum_comm _ _ _ _
    _ = ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * branchedWeight n i * branchedWeight m (k - i) :=
        Finset.sum_congr rfl fun i _ => h2 i

/-- **The coefficient at fixed sheet numbers.** The sum of the polynomial `p_j` of the expansion,
`orderPoly t (c(δ) + c(δ')) (n - m) j`, over the diagrams `δ` with `n` boxes and `δ'` with `m`
boxes is `sheetCoef t j n m`. -/
theorem sum_pair_orderPoly (t : ℝ) (j n m : ℕ) :
    ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m,
        orderPoly t ((content δ + content δ' : ℤ) : ℝ) ((n : ℝ) - m) j = sheetCoef t j n m := by
  simp only [orderPoly, sheetCoef]
  refine (sum_sum_sum_comm _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_pair_content_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ' _ => ?_
  rw [neg_mul_eq_neg_mul, mul_pow]
  ring

/-! ## Regrouping the sum over pairs of diagrams by the pair of sizes -/

/-- `e^{-(t/2) k} = (e^{-t/2})^k`. -/
private theorem exp_weight (t : ℝ) (k : ℕ) :
    Real.exp (-(t / 2 * (k : ℝ))) = Real.exp (-(t / 2)) ^ k := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- The term of a pair of diagrams with `n` and `m` boxes. -/
private def fibreTerm (t : ℝ) (j n m : ℕ) (d : Diagram × Diagram) : ℝ :=
  Real.exp (-(t / 2)) ^ (n + m) *
    orderPoly t ((content d.1 + content d.2 : ℤ) : ℝ) ((n : ℝ) - m) j

/-- The pairs of diagrams with `n` and `m` boxes contribute `e^{-t(n+m)/2} · sheetCoef t j n m`
to `coefSU j t`. -/
theorem tsum_sizePair_fibre (t : ℝ) (j n m : ℕ) :
    ∑' d : sizePair ⁻¹' {(n, m)},
        Real.exp (-(t / 2 * ((size d.1.1 + size d.1.2 : ℕ) : ℝ))) *
          orderPoly t ((content d.1.1 + content d.1.2 : ℤ) : ℝ)
            ((size d.1.1 : ℝ) - size d.1.2) j =
      Real.exp (-(t / 2)) ^ (n + m) * sheetCoef t j n m := by
  have hset : (sizePair ⁻¹' {(n, m)} : Set (Diagram × Diagram)) =
      ↑(Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m) := by
    ext d
    show (size d.1, size d.2) = (n, m) ↔ d ∈ Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m
    rw [Finset.mem_product, Hurwitz.mem_diagrams, Hurwitz.mem_diagrams, Prod.mk.injEq]
  have h1 : ∑' d : sizePair ⁻¹' {(n, m)},
      Real.exp (-(t / 2 * ((size d.1.1 + size d.1.2 : ℕ) : ℝ))) *
        orderPoly t ((content d.1.1 + content d.1.2 : ℤ) : ℝ)
          ((size d.1.1 : ℝ) - size d.1.2) j =
      ∑' d : sizePair ⁻¹' {(n, m)}, fibreTerm t j n m d.1 :=
    tsum_congr fun d => by
      have hd : (size d.1.1, size d.1.2) = (n, m) := d.2
      obtain ⟨hn, hm⟩ := Prod.mk.inj hd
      rw [fibreTerm, hn, hm, exp_weight]
  have h2 : ∑' d : sizePair ⁻¹' {(n, m)}, fibreTerm t j n m d.1 =
      ∑' d : (↑(Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m) : Set (Diagram × Diagram)),
        fibreTerm t j n m d.1 :=
    tsum_congr_set_coe (fibreTerm t j n m) hset
  have h3 : ∑' d : (↑(Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m) : Set (Diagram × Diagram)),
      fibreTerm t j n m d.1 =
        ∑ d ∈ Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m, fibreTerm t j n m d :=
    Finset.tsum_subtype' _ (fibreTerm t j n m)
  have h4 : ∑ d ∈ Hurwitz.diagrams n ×ˢ Hurwitz.diagrams m, fibreTerm t j n m d =
      ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m, fibreTerm t j n m (δ, δ') :=
    Finset.sum_product _ _ _
  have h5 : ∑ δ ∈ Hurwitz.diagrams n, ∑ δ' ∈ Hurwitz.diagrams m, fibreTerm t j n m (δ, δ') =
      Real.exp (-(t / 2)) ^ (n + m) * sheetCoef t j n m := by
    rw [← sum_pair_orderPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    exact (Finset.mul_sum _ _ _).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Every coefficient of the `1/N` expansion through counts of covers**, as a convergent sum.
For `t > 0` and every `j` the family `e^{-t(n+m)/2} · sheetCoef t j n m`, indexed by the pairs of
sheet numbers `(n, m)`, is summable with sum `coefSU j t`. -/
theorem hasSum_coefSU_covers {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasSum (fun p : ℕ × ℕ => Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2)
      (coefSU j t) := by
  have h := (summable_coefSU ht j).hasSum.tsum_fiberwise sizePair
  rw [coefSU]
  exact h.congr_fun fun p => (tsum_sizePair_fibre t j p.1 p.2).symm

/-- The family `e^{-t(n+m)/2} · sheetCoef t j n m` over the pairs of sheet numbers is summable
for `t > 0`. -/
theorem summable_sheetCoef {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Summable fun p : ℕ × ℕ => Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
  (hasSum_coefSU_covers ht j).summable

/-- **The Gross–Taylor form of the coefficients.** For `t > 0` the coefficient of `N⁻ʲ` in the
expansion of the SU(N) torus partition function is the sum over the pairs of sheet numbers
`(n, m)` of `e^{-t(n+m)/2}` times the finite combination `sheetCoef t j n m` of counts of
covers. -/
theorem coefSU_eq_covers {t : ℝ} (ht : 0 < t) (j : ℕ) :
    coefSU j t =
      ∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
  (hasSum_coefSU_covers ht j).tsum_eq.symm

/-! ## The expansion with these coefficients -/

/-- **The `1/N` expansion with coefficients counted by covers.** For `t > 0` and every `h`,
`Nʰ (torusZSU N t - ∑_{j<h} C_j / Nʲ) → C_h`, where
`C_j = ∑_{n,m} e^{-t(n+m)/2} sheetCoef t j n m`. This is `torusZSU_orders` with `coefSU`
rewritten by `coefSU_eq_covers`. -/
theorem torusZSU_orders_covers {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h *
      (torusZSU N t - ∑ j ∈ range h,
        (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2) /
          (N : ℝ) ^ j)) atTop
      (𝓝 (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t h p.1 p.2)) := by
  have e : ∀ j, coefSU j t =
      ∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
    coefSU_eq_covers ht
  have key := torusZSU_orders ht h
  simp only [e] at key
  exact key

/-- **The remainder of the expansion in powers of `1/N²`, with coefficients counted by covers.**
For `t > 0` and every `h` there is a constant `K` with
`|torusZSU N t - ∑_{j≤h} C_{2j} / N^{2j}| ≤ K / N^{2h+2}` for all `N ≥ 1`, where
`C_j = ∑_{n,m} e^{-t(n+m)/2} sheetCoef t j n m`. -/
theorem torusZSU_even_bound_covers {t : ℝ} (ht : 0 < t) (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |torusZSU N t - ∑ j ∈ range (h + 1),
        (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t (2 * j) p.1 p.2) /
          (N : ℝ) ^ (2 * j)| ≤ K / (N : ℝ) ^ (2 * h + 2) := by
  have e : ∀ j, coefSU j t =
      ∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
    coefSU_eq_covers ht
  have key := torusZSU_even_bound ht h
  simp only [e] at key
  exact key

/-- **The expansion in powers of `1/N²`, with coefficients counted by covers.** For `t > 0` and
every `h`, `N^{2h} (torusZSU N t - ∑_{j≤h} C_{2j} / N^{2j}) → 0`, where
`C_j = ∑_{n,m} e^{-t(n+m)/2} sheetCoef t j n m`. This is `torusZSU_evenExpansion` with `coefSU`
rewritten by `coefSU_eq_covers`. -/
theorem torusZSU_evenExpansion_covers {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) *
      (torusZSU N t - ∑ j ∈ range (h + 1),
        (∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t (2 * j) p.1 p.2) /
          (N : ℝ) ^ (2 * j))) atTop (𝓝 0) := by
  have e : ∀ j, coefSU j t =
      ∑' p : ℕ × ℕ, Real.exp (-(t / 2)) ^ (p.1 + p.2) * sheetCoef t j p.1 p.2 :=
    coefSU_eq_covers ht
  have key : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h) *
      (torusZSU N t - ∑ j ∈ range (h + 1), coefSU (2 * j) t / (N : ℝ) ^ (2 * j))) atTop
      (𝓝 0) := torusZSU_evenExpansion ht h
  simp only [e] at key
  exact key

/-! ## The first orders, and the odd orders -/

/-- With no branch points the weight is the number of Young diagrams with `n` boxes. -/
theorem branchedWeight_zero (n : ℕ) :
    branchedWeight n 0 = ((Hurwitz.diagrams n).card : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [branchedWeight, Hurwitz.coverCount_zero, Nat.cast_mul, mul_div_cancel_left₀ _ hn]

/-- There is no tuple with an odd number of transpositions. -/
theorem branchedWeight_odd (n : ℕ) {k : ℕ} (hk : Odd k) : branchedWeight n k = 0 := by
  rw [branchedWeight, Hurwitz.coverCount_odd n hk, Nat.cast_zero, zero_div]

/-- **Order `0`.** The coefficient at sheet numbers `n` and `m` is the product of the weighted
numbers of unbranched covers with `n` and with `m` sheets. -/
theorem sheetCoef_zero (t : ℝ) (n m : ℕ) :
    sheetCoef t 0 n m = branchedWeight n 0 * branchedWeight m 0 := by
  simp [sheetCoef]

/-- Order `0` again: the product of the numbers of Young diagrams with `n` and with `m` boxes. -/
theorem sheetCoef_zero_card (t : ℝ) (n m : ℕ) :
    sheetCoef t 0 n m =
      ((Hurwitz.diagrams n).card : ℝ) * ((Hurwitz.diagrams m).card : ℝ) := by
  rw [sheetCoef_zero, branchedWeight_zero, branchedWeight_zero]

/-- **Order `2`.** Two branch points distributed over the two covers, with weight `t²/2`, or no
branch point and one insertion of `t (n-m)²/2`. -/
theorem sheetCoef_two (t : ℝ) (n m : ℕ) :
    sheetCoef t 2 n m =
      t ^ 2 / 2 * (branchedWeight n 2 * branchedWeight m 0 +
          2 * branchedWeight n 1 * branchedWeight m 1 +
          branchedWeight n 0 * branchedWeight m 2) +
        t * ((n : ℝ) - m) ^ 2 / 2 * (branchedWeight n 0 * branchedWeight m 0) := by
  simp [sheetCoef, Finset.sum_range_succ, Nat.factorial]
  left
  ring

/-- **Odd orders vanish at every pair of sheet numbers.** For odd `j` each term of `sheetCoef`
contains a cover with an odd number of branch points, and there is none. -/
theorem sheetCoef_odd (t : ℝ) {j : ℕ} (hj : Odd j) (n m : ℕ) : sheetCoef t j n m = 0 := by
  rw [sheetCoef]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : 2 * l ≤ j := by
    have := Finset.mem_range.mp hl
    omega
  have hk : Odd (j - 2 * l) := by
    obtain ⟨a, ha⟩ := hj
    exact ⟨a - l, by omega⟩
  have hz : ∑ i ∈ range (j - 2 * l + 1),
      ((j - 2 * l).choose i : ℝ) * branchedWeight n i * branchedWeight m (j - 2 * l - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ j - 2 * l := by
      have := Finset.mem_range.mp hi
      omega
    rcases Nat.even_or_odd i with he | ho
    · have hodd : Odd (j - 2 * l - i) := by
        obtain ⟨a, ha⟩ := hk
        obtain ⟨b, hb⟩ := he
        exact ⟨a - b, by omega⟩
      rw [branchedWeight_odd m hodd, mul_zero]
    · rw [branchedWeight_odd n ho, mul_zero, zero_mul]
  rw [hz, mul_zero]

end
end Theory.EuclideanWord.Strings
