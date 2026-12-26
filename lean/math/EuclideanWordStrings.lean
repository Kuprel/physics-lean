import math.EuclideanWordWinding

/-!
# U(N) gauge theory on a torus at large N is a theory of free strings

Two-dimensional Yang–Mills theory with the heat kernel action can be solved on every closed
surface. On a torus, Migdal's formula gives the partition function as a sum over the irreducible
representations `R` of the gauge group, each weighted by `exp(-g² · area · C₂(R) / 2)`, where `C₂`
is the quadratic Casimir. For U(N) the irreducible representations are labelled by their highest
weights, nonincreasing sequences `w` of `N` integers, and `C₂(w) = ∑ᵢ wᵢ (wᵢ + N - 1 - 2i)`. With
't Hooft's scaling `g² = λ/N` and `t = λ · area` the partition function is `torusZ N t`.

This file proves the leading term of Gross and Taylor's string expansion. As `N → ∞` the partition
function converges to

  `(∑ₘ e^{-t m²/2}) · (∑ₙ p(n) e^{-n t/2})²`,

where `p(n)` is the number of partitions of `n`. The first factor is the U(1) flux sum of row 7i.
In the second, `p(n) · n!` is the number of commuting pairs of permutations of `n` sheets, that is,
of homomorphisms from the fundamental group `ℤ²` of the torus to the symmetric group. These are the
monodromies of the `n`-sheeted covering maps of the torus, so `p(n)` counts those covering maps,
each weighted by the inverse of its number of automorphisms. A covering map is a string worldsheet
wrapped on the target torus without folds, and `e^{-n t/2}` is its area weight: the string tension
is `λ/2`. The square comes from the two orientations of the sheets, the chiral and antichiral
sectors of Gross and Taylor. So at leading order the large-`N` gauge theory on a torus is a theory
of free strings.

The proof writes each highest weight relative to its middle row: a charge `m`, the Young diagram of
the rows above it and the Young diagram of the rows below it. The Casimir is at least
`N/2 · (m² + |λ| + |μ|)`, which bounds every term uniformly in `N`, and Tannery's theorem passes to
the limit term by term.

Migdal's formula and Weyl's classification of the irreducible representations of U(N) are taken
as the definition of the continuum theory. Rows 7h and 7j derive the analogous statements from
Wilson's lattice theory for U(1) and SU(2), and `torusZ_one` checks the U(1) case against row 7i.
Branch points, which give the corrections in `1/N`, and surfaces other than the torus are not
treated.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Migdal's partition function -/

/-- The highest weights of U(N): nonincreasing sequences of `N` integers. They label the
irreducible representations of U(N). -/
abbrev Weight (N : ℕ) := {w : Fin N → ℤ // Antitone w}

/-- The quadratic Casimir of the irreducible representation of U(N) with highest weight `w`. -/
def casimir (N : ℕ) (w : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, w i * (w i + N - 1 - 2 * ((i : ℕ) : ℤ))

/-- Migdal's partition function of two-dimensional U(N) Yang–Mills theory on a torus, with the
heat kernel action and 't Hooft coupling `λ = g² N`. The parameter `t` is `λ` times the area. -/
def torusZ (N : ℕ) (t : ℝ) : ℝ :=
  ∑' w : Weight N, Real.exp (-(t / (2 * N) * casimir N w.1))

/-- The Casimir is the kinetic energy of `N` free fermions above their ground state. The fermion
of row `i` has momentum `wᵢ + (N - 1)/2 - i`, written here doubled to stay in the integers. -/
theorem casimir_fermions (N : ℕ) (w : Fin N → ℤ) :
    4 * casimir N w = ∑ i : Fin N, ((2 * w i + N - 1 - 2 * ((i : ℕ) : ℤ)) ^ 2 -
      ((N : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) ^ 2) := by
  rw [casimir, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The doubled momenta of the fermions differ by at least two, so no two fermions share a
momentum: the exclusion principle. -/
theorem momenta_distinct {N : ℕ} (w : Weight N) {i j : Fin N} (h : i < j) :
    2 * w.1 j + N - 1 - 2 * ((j : ℕ) : ℤ) + 2 ≤ 2 * w.1 i + N - 1 - 2 * ((i : ℕ) : ℤ) := by
  have h1 := w.2 h.le
  have h2 : ((i : ℕ) : ℤ) + 1 ≤ ((j : ℕ) : ℤ) := by
    have := Fin.lt_def.mp h
    omega
  linarith

/-- A highest weight of U(1) is its charge. -/
def chargeEquiv : ℤ ≃ Weight 1 where
  toFun m := ⟨fun _ => m, fun _ _ _ => le_rfl⟩
  invFun w := w.1 0
  left_inv _ := rfl
  right_inv w := Subtype.ext (funext fun i => congrArg w.1 (Subsingleton.elim 0 i))

/-- For U(1) the Casimir is the square of the charge, and the partition function is the flux sum
of row 7i. -/
theorem torusZ_one (t : ℝ) : torusZ 1 t = ∑' m : ℤ, Winding.fluxWeight t m := by
  rw [torusZ, ← chargeEquiv.tsum_eq]
  refine tsum_congr fun m => ?_
  have hc : casimir 1 (chargeEquiv m).1 = m ^ 2 := by
    rw [casimir, Fin.sum_univ_one]
    show m * (m + ((1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) = m ^ 2
    push_cast
    ring
  rw [hc, Winding.fluxWeight]
  congr 1
  push_cast
  ring

/-- The U(1) theory on a torus obeys the flux–instanton duality of row 7i. -/
theorem torusZ_one_instanton {t : ℝ} (ht : 0 < t) :
    torusZ 1 t = Real.sqrt (2 * π / t) * ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t)) := by
  rw [torusZ_one]
  exact Winding.flux_instanton ht

/-! ## Highest weights indexed by natural numbers -/

/-- The entries of a highest weight, indexed by natural numbers and extended by zero. -/
def entry {N : ℕ} (w : Fin N → ℤ) (i : ℕ) : ℤ := if h : i < N then w ⟨i, h⟩ else 0

/-- The Casimir of a sequence indexed by natural numbers. -/
def casimirN (N : ℕ) (v : ℕ → ℤ) : ℤ := ∑ i ∈ range N, v i * (v i + N - 1 - 2 * (i : ℤ))

theorem casimir_entry (N : ℕ) (w : Fin N → ℤ) : casimir N w = casimirN N (entry w) := by
  rw [casimir, casimirN, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entry, dite_eq_left i.isLt, Fin.eta]

theorem casimirN_congr {N : ℕ} {u v : ℕ → ℤ} (h : ∀ i < N, u i = v i) :
    casimirN N u = casimirN N v :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem entry_anti {N : ℕ} (w : Weight N) {a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    entry w.1 b ≤ entry w.1 a := by
  rw [entry, entry, dite_eq_left hb, dite_eq_left (lt_of_le_of_lt hab hb)]
  exact w.2 (Fin.mk_le_mk.mpr hab)

/-! ## Young diagrams -/

/-- A Young diagram, recorded by the number `δ j` of its columns of height `j + 1`. -/
abbrev Diagram := ℕ →₀ ℕ

/-- The number of boxes of a diagram. -/
def size (δ : Diagram) : ℕ := δ.sum fun j c => c * (j + 1)

/-- The diagram has at most `K` rows. -/
def Fits (K : ℕ) (δ : Diagram) : Prop := ∀ j, K ≤ j → δ j = 0

/-- The length of row `i` of a diagram with at most `K` rows. -/
def row (K : ℕ) (δ : Diagram) (i : ℕ) : ℕ := ∑ j ∈ Ico i K, δ j

theorem fits_mono {L K : ℕ} {δ : Diagram} (h : Fits L δ) (hLK : L ≤ K) : Fits K δ :=
  fun j hj => h j (hLK.trans hj)

theorem exists_fits (δ : Diagram) : ∃ L, Fits L δ := by
  refine ⟨δ.support.sup id + 1, fun j hj => ?_⟩
  by_contra hne
  have h : j ≤ δ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

theorem support_fits {K : ℕ} {δ : Diagram} (hδ : Fits K δ) : δ.support ⊆ range K := by
  intro j hj
  rw [Finset.mem_range]
  by_contra h
  exact Finsupp.mem_support_iff.mp hj (hδ j (not_lt.mp h))

theorem row_anti (K : ℕ) (δ : Diagram) {a b : ℕ} (h : a ≤ b) : row K δ b ≤ row K δ a :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left h)

theorem row_of_le {K i : ℕ} (δ : Diagram) (h : K ≤ i) : row K δ i = 0 := by
  rw [row, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

theorem row_succ {K i : ℕ} (δ : Diagram) (h : i < K) : row K δ i = δ i + row K δ (i + 1) := by
  rw [row, row, Finset.sum_eq_sum_Ico_succ_bot h]

theorem row_succ_top {K i : ℕ} (δ : Diagram) (h : i ≤ K) :
    row (K + 1) δ i = row K δ i + δ K := by
  rw [row, row, Finset.sum_Ico_succ_top h]

theorem row_stable {L K : ℕ} {δ : Diagram} (hδ : Fits L δ) (h : L ≤ K) (i : ℕ) :
    row K δ i = row L δ i := by
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_right h) fun j hj hj' => ?_).symm
  rw [Finset.mem_Ico] at hj hj'
  exact hδ j (by omega)

theorem sum_rows (K : ℕ) (δ : Diagram) :
    ∑ i ∈ range K, row K δ i = ∑ j ∈ range K, δ j * (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ∑ i ∈ range K, row (K + 1) δ i = ∑ i ∈ range K, (row K δ i + δ K) :=
      Finset.sum_congr rfl fun i hi => row_succ_top δ (Finset.mem_range.mp hi).le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e, Finset.sum_add_distrib, ih,
      row_succ_top δ le_rfl, row_of_le δ le_rfl, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

theorem size_fits {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    size δ = ∑ j ∈ range K, δ j * (j + 1) := by
  rw [size, Finsupp.sum_of_support_subset δ (support_fits hδ) (fun j c => c * (j + 1))
    (fun j _ => zero_mul _)]

theorem rows_size {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    ∑ i ∈ range K, row K δ i = size δ := by
  rw [sum_rows, size_fits hδ]

theorem rows_size_int {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    ∑ i ∈ range K, (row K δ i : ℤ) = size δ := by
  rw [← Nat.cast_sum, rows_size hδ]

/-! ## Highest weights relative to the middle row -/

/-- A charge and two Young diagrams: the chiral diagram of the rows above the middle row and the
antichiral diagram of the rows below it. -/
abbrev Sector := ℤ × Diagram × Diagram

/-- The highest weight with `A` rows above the middle row and `B` rows below it. The middle row is
the charge, the rows above exceed it by the chiral diagram, and the rows below fall short of it by
the antichiral diagram, read from the bottom. -/
def assemble (A B : ℕ) (g : Sector) (i : ℕ) : ℤ :=
  if i ≤ A then g.1 + row A g.2.1 i else g.1 - row B g.2.2 (A + B - i)

theorem assemble_mk (A B : ℕ) (m : ℤ) (δ δ' : Diagram) (i : ℕ) :
    assemble A B (m, δ, δ') i = if i ≤ A then m + row A δ i else m - row B δ' (A + B - i) :=
  rfl

theorem assemble_low {A B i : ℕ} (m : ℤ) (δ δ' : Diagram) (h : i ≤ A) :
    assemble A B (m, δ, δ') i = m + row A δ i := by
  rw [assemble_mk, ite_eq_left h]

theorem assemble_high {A B j : ℕ} (m : ℤ) (δ δ' : Diagram) (h : j ≤ B) :
    assemble A B (m, δ, δ') (A + B - j) = m - row B δ' j := by
  rw [assemble_mk]
  by_cases h' : A + B - j ≤ A
  · have e1 : A + B - j = A := by omega
    have e2 : j = B := by omega
    rw [ite_eq_left h', e1, e2, row_of_le δ le_rfl, row_of_le δ' le_rfl, Nat.cast_zero, add_zero,
      sub_zero]
  · rw [ite_eq_right h', show A + B - (A + B - j) = j by omega]

theorem assemble_antitone (A B : ℕ) (g : Sector) : Antitone (assemble A B g) := by
  obtain ⟨m, δ, δ'⟩ := g
  refine antitone_nat_of_succ_le fun n => ?_
  rw [assemble_mk, assemble_mk]
  by_cases h1 : n + 1 ≤ A
  · rw [ite_eq_left h1, ite_eq_left (by omega : n ≤ A)]
    have h : (row A δ (n + 1) : ℤ) ≤ row A δ n := by
      exact_mod_cast row_anti A δ (Nat.le_succ n)
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : n ≤ A
    · rw [ite_eq_left h2]
      have a : (0 : ℤ) ≤ row B δ' (A + B - (n + 1)) := Nat.cast_nonneg _
      have b : (0 : ℤ) ≤ row A δ n := Nat.cast_nonneg _
      linarith
    · rw [ite_eq_right h2]
      have h : (row B δ' (A + B - n) : ℤ) ≤ row B δ' (A + B - (n + 1)) := by
        exact_mod_cast row_anti B δ' (show A + B - (n + 1) ≤ A + B - n by omega)
      linarith

/-- The differences of consecutive entries below `K`, as a diagram with at most `K` rows. -/
def diffs (K : ℕ) (x : ℕ → ℤ) : Diagram :=
  Finsupp.onFinset (range K) (fun j => if j < K then (x j - x (j + 1)).toNat else 0)
    fun j hj => by
      rw [Finset.mem_range]
      by_contra h
      exact hj (ite_eq_right h)

theorem diffs_apply (K : ℕ) (x : ℕ → ℤ) (j : ℕ) :
    diffs K x j = if j < K then (x j - x (j + 1)).toNat else 0 := rfl

theorem diffs_fits (K : ℕ) (x : ℕ → ℤ) : Fits K (diffs K x) := fun j hj => by
  rw [diffs_apply, ite_eq_right (by omega)]

theorem tele (x : ℕ → ℤ) {i K : ℕ} (h : i ≤ K) :
    ∑ j ∈ Ico i K, (x j - x (j + 1)) = x i - x K := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; ring

theorem row_diffs {K i : ℕ} (x : ℕ → ℤ) (hx : ∀ j, i ≤ j → j < K → x (j + 1) ≤ x j)
    (h : i ≤ K) : (row K (diffs K x) i : ℤ) = x i - x K := by
  rw [← tele x h, row, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [diffs_apply, ite_eq_left hj.2, Int.toNat_of_nonneg (by linarith [hx j hj.1 hj.2])]

/-- The sector of a sequence, split at row `A`. -/
def sectorOf (A B : ℕ) (v : ℕ → ℤ) : Sector :=
  (v A, diffs A v, diffs B fun j => -v (A + B - j))

theorem assemble_sectorOf (A B : ℕ) (v : ℕ → ℤ) (hv : ∀ a b, a ≤ b → b ≤ A + B → v b ≤ v a)
    {i : ℕ} (hi : i ≤ A + B) : assemble A B (sectorOf A B v) i = v i := by
  show assemble A B (v A, diffs A v, diffs B fun j => -v (A + B - j)) i = v i
  rw [assemble_mk]
  by_cases h : i ≤ A
  · rw [ite_eq_left h, row_diffs v (fun j _ hj => hv j (j + 1) (Nat.le_succ j) (by omega)) h]
    ring
  · have hx : ∀ j, A + B - i ≤ j → j < B →
        (fun j => -v (A + B - j)) (j + 1) ≤ (fun j => -v (A + B - j)) j := by
      intro j _ hj
      simp only [neg_le_neg_iff]
      exact hv (A + B - (j + 1)) (A + B - j) (by omega) (by omega)
    rw [ite_eq_right h, row_diffs (fun j => -v (A + B - j)) hx (by omega : A + B - i ≤ B)]
    rw [show A + B - (A + B - i) = i by omega, show A + B - B = A by omega]
    ring

theorem sectorOf_assemble (A B : ℕ) (g : Sector) (h1 : Fits A g.2.1) (h2 : Fits B g.2.2) :
    sectorOf A B (assemble A B g) = g := by
  obtain ⟨m, δ, δ'⟩ := g
  have h1' : Fits A δ := h1
  have h2' : Fits B δ' := h2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show assemble A B (m, δ, δ') A = m
    rw [assemble_low m δ δ' le_rfl, row_of_le δ le_rfl, Nat.cast_zero, add_zero]
  · show diffs A (assemble A B (m, δ, δ')) = δ
    ext j
    rw [diffs_apply]
    by_cases hj : j < A
    · rw [ite_eq_left hj, assemble_low m δ δ' hj.le, assemble_low (i := j + 1) m δ δ' hj,
        row_succ δ hj]
      have e : m + ((δ j + row A δ (j + 1) : ℕ) : ℤ) - (m + (row A δ (j + 1) : ℤ)) = δ j := by
        push_cast
        ring
      rw [e, Int.toNat_natCast]
    · rw [ite_eq_right hj, h1' j (not_lt.mp hj)]
  · show diffs B (fun j => -assemble A B (m, δ, δ') (A + B - j)) = δ'
    ext j
    rw [diffs_apply]
    by_cases hj : j < B
    · rw [ite_eq_left hj, assemble_high m δ δ' hj.le, assemble_high (j := j + 1) m δ δ' hj,
        row_succ δ' hj]
      have e : -(m - ((δ' j + row B δ' (j + 1) : ℕ) : ℤ)) - -(m - (row B δ' (j + 1) : ℤ)) =
          δ' j := by
        push_cast
        ring
      rw [e, Int.toNat_natCast]
    · rw [ite_eq_right hj, h2' j (not_lt.mp hj)]

theorem sectorOf_congr {A B : ℕ} {u v : ℕ → ℤ} (h : ∀ i ≤ A + B, u i = v i) :
    sectorOf A B u = sectorOf A B v := by
  refine Prod.ext (h A (by omega)) (Prod.ext ?_ ?_)
  · ext j
    show diffs A u j = diffs A v j
    rw [diffs_apply, diffs_apply]
    by_cases hj : j < A
    · rw [ite_eq_left hj, ite_eq_left hj, h j (by omega), h (j + 1) (by omega)]
    · rw [ite_eq_right hj, ite_eq_right hj]
  · ext j
    show diffs B (fun j => -u (A + B - j)) j = diffs B (fun j => -v (A + B - j)) j
    rw [diffs_apply, diffs_apply]
    by_cases hj : j < B
    · rw [ite_eq_left hj, ite_eq_left hj, h (A + B - j) (by omega), h (A + B - (j + 1)) (by omega)]
    · rw [ite_eq_right hj, ite_eq_right hj]

/-! ## The Casimir in terms of the sector -/

theorem sum_split (A B : ℕ) (F : ℕ → ℤ) :
    ∑ i ∈ range (A + 1 + B), F i = ∑ i ∈ range A, F i + F A + ∑ j ∈ range B, F (A + B - j) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  show F (A + 1 + (B - 1 - j)) = F (A + B - j)
  congr 1
  omega

theorem sum_lin (n : ℕ) (c : ℤ) : ∑ i ∈ range n, (c - 2 * (i : ℤ)) = n * c - (n * n - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem casimir_assemble_raw (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      ∑ i ∈ range A, (m + row A δ i) * (m + row A δ i + A + B - 2 * i) + m * (m + B - A) +
        ∑ j ∈ range B, (m - row B δ' j) * (m - row B δ' j - A - B + 2 * j) := by
  rw [casimirN, sum_split]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [assemble_low m δ δ' (Finset.mem_range.mp hi).le]
    push_cast
    ring
  · rw [assemble_low m δ δ' le_rfl, row_of_le δ le_rfl]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [assemble_high m δ δ' hj'.le, Nat.cast_sub (show j ≤ A + B by omega)]
    push_cast
    ring

/-- The Casimir of an assembled highest weight: the charge, the squares of the rows shifted by
the charge, and the rows weighted by their distance from the bottom or the top. -/
theorem casimir_assemble (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      m ^ 2 + ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) +
        ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) := by
  rw [casimir_assemble_raw]
  have hA : ∑ i ∈ range A, (m + row A δ i) * (m + row A δ i + A + B - 2 * i) =
      ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) +
        m * ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ j ∈ range B, (m - row B δ' j) * (m - row B δ' j - A - B + 2 * j) =
      ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) -
        m * ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB, sum_lin, sum_lin]
  ring

/-- The part of the Casimir that stays bounded as rows are added. -/
def rem (K : ℕ) (δ : Diagram) (m : ℤ) : ℤ :=
  ∑ i ∈ range K, (row K δ i : ℤ) * (2 * m + row K δ i - 2 * i - 1)

theorem casimir_assemble_norm (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      ((A + 1 + B : ℕ) : ℤ) * (m ^ 2 + ∑ i ∈ range A, (row A δ i : ℤ) +
        ∑ j ∈ range B, (row B δ' j : ℤ)) + rem A δ m + rem B δ' (-m) := by
  rw [casimir_assemble]
  have hA : ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) =
      A * m ^ 2 + ((A : ℤ) + B + 1) * ∑ i ∈ range A, (row A δ i : ℤ) + rem A δ m := by
    rw [rem, show (A : ℤ) * m ^ 2 = ∑ i ∈ range A, m ^ 2 by simp, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) =
      B * m ^ 2 + ((A : ℤ) + B + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) + rem B δ' (-m) := by
    rw [rem, show (B : ℤ) * m ^ 2 = ∑ j ∈ range B, m ^ 2 by simp, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB]
  push_cast
  ring

theorem rem_stable {L K : ℕ} {δ : Diagram} (hδ : Fits L δ) (h : L ≤ K) (m : ℤ) :
    rem K δ m = rem L δ m := by
  rw [rem, rem]
  simp_rw [row_stable hδ h]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr h) fun i _ hi' => ?_).symm
  have hLi : L ≤ i := by simpa using hi'
  rw [row_of_le δ hLi, Nat.cast_zero, zero_mul]

/-- Chebyshev's sum inequality for a nonincreasing sequence against the weights `K - 1 - 2i`,
which sum to zero. -/
theorem cheb_sum (x : ℕ → ℤ) (hx : Antitone x) (K : ℕ) :
    0 ≤ ∑ i ∈ range K, ((K : ℤ) - 1 - 2 * i) * x i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ i ∈ range K, (((K + 1 : ℕ) : ℤ) - 1 - 2 * i) * x i =
        ∑ i ∈ range K, ((K : ℤ) - 1 - 2 * i) * x i + ∑ i ∈ range K, x i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 : 0 ≤ ∑ i ∈ range K, (x i - x K) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hx (Finset.mem_range.mp hi).le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (((K + 1 : ℕ) : ℤ) - 1 - 2 * ((K : ℕ) : ℤ)) * x K = -((K : ℤ) * x K) := by
      push_cast
      ring
    rw [Finset.sum_range_succ, h1, h3]
    linarith

/-- The Casimir is at least `1 + min A B` times the charge squared plus the number of boxes. -/
theorem casimir_lower (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    ((1 + min A B : ℕ) : ℤ) * (m ^ 2 + ∑ i ∈ range A, (row A δ i : ℤ) +
      ∑ j ∈ range B, (row B δ' j : ℤ)) ≤ casimirN (A + 1 + B) (assemble A B (m, δ, δ')) := by
  rw [casimir_assemble, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcA : ((1 + min A B : ℕ) : ℤ) ≤ 1 + A := by push_cast; omega
  have hcB : ((1 + min A B : ℕ) : ℤ) ≤ 1 + B := by push_cast; omega
  have hSA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have p2 : ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    have h : 0 ≤ ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i :=
      cheb_sum (fun i => (row A δ i : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti A δ hab)) A
    have e : ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i =
        ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i +
          ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  have p3 : ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    have h : 0 ≤ ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j :=
      cheb_sum (fun j => (row B δ' j : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti B δ' hab)) B
    have e : ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j =
        ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j +
          ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  have p1 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤
      m ^ 2 + ∑ i ∈ range A, (m + row A δ i) ^ 2 + ∑ j ∈ range B, (m - row B δ' j) ^ 2 := by
    rcases le_or_gt 0 m with hm | hm
    · have q : ∑ i ∈ range A, m ^ 2 ≤ ∑ i ∈ range A, (m + row A δ i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have := (Nat.cast_nonneg (row A δ i) : (0 : ℤ) ≤ row A δ i)
          nlinarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at q
      have q2 : 0 ≤ ∑ j ∈ range B, (m - row B δ' j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have q3 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤ (1 + A) * m ^ 2 :=
        mul_le_mul_of_nonneg_right hcA (sq_nonneg m)
      linarith
    · have q : ∑ j ∈ range B, m ^ 2 ≤ ∑ j ∈ range B, (m - row B δ' j) ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          have := (Nat.cast_nonneg (row B δ' j) : (0 : ℤ) ≤ row B δ' j)
          nlinarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at q
      have q2 : 0 ≤ ∑ i ∈ range A, (m + row A δ i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have q3 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤ (1 + B) * m ^ 2 :=
        mul_le_mul_of_nonneg_right hcB (sq_nonneg m)
      linarith
  have r2 : ((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith) hSA
  have r3 : ((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith) hSB
  rw [mul_add, mul_add]
  linarith

/-! ## The partition function as a sum over sectors -/

/-- The number of rows above the middle row. -/
def up (N : ℕ) : ℕ := (N - 1) / 2

/-- The number of rows below the middle row. -/
def down (N : ℕ) : ℕ := N / 2

theorem up_down {N : ℕ} (hN : 1 ≤ N) : up N + 1 + down N = N := by
  unfold up down
  omega

open Classical in
/-- The summand of Migdal's sum for U(N), indexed by sectors. It vanishes unless both diagrams fit
beside the middle row. -/
def summand (N : ℕ) (t : ℝ) (g : Sector) : ℝ :=
  if Fits (up N) g.2.1 ∧ Fits (down N) g.2.2 then
    Real.exp (-(t / (2 * N) * casimirN N (assemble (up N) (down N) g)))
  else 0

/-- The sector of a highest weight. -/
def sectorMap (N : ℕ) (w : Weight N) : Sector := sectorOf (up N) (down N) (entry w.1)

theorem assemble_sectorMap {N : ℕ} (hN : 1 ≤ N) (w : Weight N) {i : ℕ} (hi : i < N) :
    assemble (up N) (down N) (sectorMap N w) i = entry w.1 i := by
  have h := up_down hN
  exact assemble_sectorOf _ _ _ (fun a b hab hb => entry_anti w hab (by omega)) (by omega)

theorem sectorMap_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (sectorMap N) := by
  intro w₁ w₂ h
  apply Subtype.ext
  funext i
  have h1 := assemble_sectorMap hN w₁ i.isLt
  have h2 := assemble_sectorMap hN w₂ i.isLt
  rw [h] at h1
  have e := h1.symm.trans h2
  simpa only [entry, dite_eq_left i.isLt, Fin.eta] using e

theorem summand_sectorMap {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (w : Weight N) :
    summand N t (sectorMap N w) = Real.exp (-(t / (2 * N) * casimir N w.1)) := by
  have hc : Fits (up N) (sectorMap N w).2.1 ∧ Fits (down N) (sectorMap N w).2.2 :=
    ⟨diffs_fits _ _, diffs_fits _ _⟩
  rw [summand, ite_eq_left hc, casimir_entry, casimirN_congr fun i hi => assemble_sectorMap hN w hi]

theorem summand_support {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Function.support (summand N t) ⊆ Set.range (sectorMap N) := by
  intro g hg
  have hfit : Fits (up N) g.2.1 ∧ Fits (down N) g.2.2 := by
    by_contra h
    exact hg (by rw [summand, ite_eq_right h])
  have h := up_down hN
  refine ⟨⟨fun i => assemble (up N) (down N) g i,
    (assemble_antitone _ _ g).comp_monotone fun _ _ hab => hab⟩, ?_⟩
  have e : ∀ i ≤ up N + down N,
      entry (fun i : Fin N => assemble (up N) (down N) g i) i = assemble (up N) (down N) g i := by
    intro i hi
    rw [entry, dite_eq_left (show i < N by omega)]
  exact (sectorOf_congr e).trans (sectorOf_assemble _ _ g hfit.1 hfit.2)

/-- Migdal's sum, reindexed by sectors. -/
theorem torusZ_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : torusZ N t = ∑' g, summand N t g := by
  rw [torusZ, ← (sectorMap_injective hN).tsum_eq (summand_support hN t)]
  exact tsum_congr fun w => (summand_sectorMap hN t w).symm

/-! ## A bound uniform in `N` -/

theorem geom_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) (V : ℕ) :
    ∑ c ∈ range V, y ^ c ≤ 1 + y / (1 - x) := by
  have hy1 : y < 1 := hyx.trans_lt hx
  have hpos : 0 < 1 - y := by linarith
  have h1 : ∑ c ∈ range V, y ^ c ≤ (1 - y)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hy0 hy1]
    exact (summable_geometric_of_lt_one hy0 hy1).sum_le_tsum _ fun c _ => pow_nonneg hy0 c
  have h2 : (1 - y)⁻¹ = 1 + y * (1 - y)⁻¹ := by
    have := mul_inv_cancel₀ hpos.ne'
    linear_combination this
  have h3 : (1 - y)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h4 : y * (1 - y)⁻¹ ≤ y * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left h3 hy0
  rw [div_eq_mul_inv]
  linarith

/-- The column counts of a diagram below height `M`. -/
def cols (M : ℕ) (δ : Diagram) (j : Fin M) : ℕ := δ j

/-- Young diagrams weighted by `x` per box form a convergent sum for `0 ≤ x < 1`. -/
theorem diagram_summable {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun δ : Diagram => x ^ size δ := by
  refine summable_of_sum_le (c := Real.exp (x / (1 - x) ^ 2)) (fun δ => pow_nonneg h0 _)
    fun F => ?_
  obtain ⟨M, hM⟩ : ∃ M, ∀ δ ∈ F, Fits M δ := by
    refine ⟨F.sup fun δ => δ.support.sup id + 1, fun δ hδ j hj => ?_⟩
    by_contra hne
    have a : j ≤ δ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have b : δ.support.sup id + 1 ≤ F.sup fun δ : Diagram => δ.support.sup id + 1 :=
      Finset.le_sup (f := fun δ : Diagram => δ.support.sup id + 1) hδ
    omega
  obtain ⟨V, hV⟩ : ∃ V, ∀ δ ∈ F, ∀ j, δ j < V := by
    refine ⟨F.sup (fun δ : Diagram => δ.support.sup δ) + 1, fun δ hδ j => ?_⟩
    have b : δ.support.sup δ ≤ F.sup fun δ : Diagram => δ.support.sup δ :=
      Finset.le_sup (f := fun δ : Diagram => δ.support.sup δ) hδ
    by_cases hj : j ∈ δ.support
    · have a : δ j ≤ δ.support.sup δ := Finset.le_sup (f := δ) hj
      omega
    · rw [Finsupp.notMem_support_iff.mp hj]
      omega
  have hy : ∀ j : Fin M, 0 ≤ x ^ ((j : ℕ) + 1) := fun j => pow_nonneg h0 _
  have hφ : Set.InjOn (cols M) F := fun δ hδ δ' hδ' h => by
    ext j
    by_cases hj : j < M
    · exact congrFun h ⟨j, hj⟩
    · rw [hM δ hδ j (not_lt.mp hj), hM δ' hδ' j (not_lt.mp hj)]
  have hsize : ∀ δ ∈ F, x ^ size δ = ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ cols M δ j := by
    intro δ hδ
    rw [size_fits (hM δ hδ), ← Finset.prod_pow_eq_pow_sum,
      ← Fin.prod_univ_eq_prod_range (fun j => x ^ (δ j * (j + 1))) M]
    refine Finset.prod_congr rfl fun j _ => ?_
    show x ^ (δ j * ((j : ℕ) + 1)) = (x ^ ((j : ℕ) + 1)) ^ δ j
    rw [← pow_mul, mul_comm]
  calc ∑ δ ∈ F, x ^ size δ
      = ∑ a ∈ F.image (cols M), ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ a j := by
        rw [Finset.sum_image hφ]
        exact Finset.sum_congr rfl hsize
    _ ≤ ∑ a ∈ Fintype.piFinset fun _ : Fin M => range V,
          ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ a j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
          fun a _ _ => Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp ha
        exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (hV δ hδ j)
    _ = ∏ j : Fin M, ∑ c ∈ range V, (x ^ ((j : ℕ) + 1)) ^ c :=
        (Finset.prod_univ_sum (fun _ : Fin M => range V)
          fun j c => (x ^ ((j : ℕ) + 1)) ^ c).symm
    _ ≤ ∏ j : Fin M, (1 + x ^ ((j : ℕ) + 1) / (1 - x)) := by
        refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun c _ => pow_nonneg (hy j) _)
          fun j _ => geom_le (hy j) ?_ h1 V
        calc x ^ ((j : ℕ) + 1) = x ^ (j : ℕ) * x := pow_succ _ _
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1.le) h0
          _ = x := one_mul x
    _ ≤ Real.exp (∑ j : Fin M, x ^ ((j : ℕ) + 1) / (1 - x)) :=
        Real.prod_one_add_le_exp_sum _ fun j => div_nonneg (hy j) (by linarith)
    _ ≤ Real.exp (x / (1 - x) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => x ^ (j + 1)) M]
        have hg : ∑ j ∈ range M, x ^ (j + 1) ≤ x / (1 - x) := by
          have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (range M)
            fun c _ => pow_nonneg h0 c
          rw [tsum_geometric_of_lt_one h0 h1] at h
          calc ∑ j ∈ range M, x ^ (j + 1) = x * ∑ j ∈ range M, x ^ j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ ≤ x * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left h h0
            _ = x / (1 - x) := (div_eq_mul_inv _ _).symm
        calc (∑ j ∈ range M, x ^ (j + 1)) / (1 - x) ≤ x / (1 - x) / (1 - x) :=
              div_le_div_of_nonneg_right hg (by linarith)
          _ = x / (1 - x) ^ 2 := by rw [div_div, sq]

/-- The bound: `e^{-t/4}` per unit of charge squared and per box. -/
def majorant (t : ℝ) (g : Sector) : ℝ :=
  Winding.fluxWeight (t / 2) g.1 *
    (Real.exp (-(t / 4)) ^ size g.2.1 * Real.exp (-(t / 4)) ^ size g.2.2)

theorem majorant_eq (t : ℝ) (m : ℤ) (δ δ' : Diagram) :
    majorant t (m, δ, δ') = Real.exp (-(t / 4 * ((m : ℝ) ^ 2 + size δ + size δ'))) := by
  rw [majorant, Winding.fluxWeight]
  dsimp only
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem majorant_summable {t : ℝ} (ht : 0 < t) : Summable (majorant t) := by
  have hy0 : 0 ≤ Real.exp (-(t / 4)) := (Real.exp_pos _).le
  have hy1 : Real.exp (-(t / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hy0 hy1
  exact (Winding.fluxWeight_summable (half_pos ht)).mul_of_nonneg
    (hd.mul_of_nonneg hd (fun _ => pow_nonneg hy0 _) (fun _ => pow_nonneg hy0 _))
    (fun m => (Winding.fluxWeight_pos _ m).le)
    (fun p => mul_nonneg (pow_nonneg hy0 _) (pow_nonneg hy0 _))

theorem summand_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (g : Sector) :
    ‖summand N t g‖ ≤ majorant t g := by
  obtain ⟨m, δ, δ'⟩ := g
  rw [summand]
  split_ifs with h
  · have ha : Fits (up N) δ := h.1
    have hb : Fits (down N) δ' := h.2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, majorant_eq]
    apply Real.exp_le_exp.mpr
    have hC := casimir_lower (up N) (down N) m δ δ'
    rw [up_down hN, rows_size_int ha, rows_size_int hb,
      min_eq_left (show up N ≤ down N by unfold up down; omega)] at hC
    have hC' : ((1 + up N : ℕ) : ℝ) * ((m : ℝ) ^ 2 + size δ + size δ') ≤
        (casimirN N (assemble (up N) (down N) (m, δ, δ')) : ℝ) := by
      exact_mod_cast hC
    have hu : (N : ℝ) ≤ 2 * ((1 + up N : ℕ) : ℝ) := by
      have : N ≤ 2 * (1 + up N) := by unfold up; omega
      exact_mod_cast this
    have hX : 0 ≤ (m : ℝ) ^ 2 + size δ + size δ' := by positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have key : t / 4 ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hN')]
      nlinarith [mul_le_mul_of_nonneg_left hu ht.le]
    rw [neg_le_neg_iff]
    calc t / 4 * ((m : ℝ) ^ 2 + size δ + size δ')
        ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) * ((m : ℝ) ^ 2 + size δ + size δ') :=
          mul_le_mul_of_nonneg_right key hX
      _ = t / (2 * N) * (((1 + up N : ℕ) : ℝ) * ((m : ℝ) ^ 2 + size δ + size δ')) := by ring
      _ ≤ t / (2 * N) * (casimirN N (assemble (up N) (down N) (m, δ, δ')) : ℝ) :=
          mul_le_mul_of_nonneg_left hC' (div_nonneg ht.le (mul_pos two_pos hN').le)
  · rw [norm_zero, majorant_eq]
    exact (Real.exp_pos _).le

/-! ## The limit -/

/-- The weight of a sector in the large-`N` limit: the U(1) flux weight of the charge and
`e^{-t/2}` per box. -/
def limitTerm (t : ℝ) (g : Sector) : ℝ :=
  Winding.fluxWeight t g.1 *
    (Real.exp (-(t / 2)) ^ size g.2.1 * Real.exp (-(t / 2)) ^ size g.2.2)

theorem limitTerm_eq (t : ℝ) (m : ℤ) (δ δ' : Diagram) :
    limitTerm t (m, δ, δ') = Real.exp (-(t / 2 * ((m : ℝ) ^ 2 + size δ + size δ'))) := by
  rw [limitTerm, Winding.fluxWeight]
  dsimp only
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem summand_tendsto (t : ℝ) (g : Sector) :
    Tendsto (fun N => summand N t g) atTop (𝓝 (limitTerm t g)) := by
  obtain ⟨m, δ, δ'⟩ := g
  obtain ⟨L1, h1⟩ := exists_fits δ
  obtain ⟨L2, h2⟩ := exists_fits δ'
  have hδ : Fits (L1 + L2) δ := fits_mono h1 (by omega)
  have hδ' : Fits (L1 + L2) δ' := fits_mono h2 (by omega)
  have hev : ∀ N, 2 * (L1 + L2) + 1 ≤ N → summand N t (m, δ, δ') =
      Real.exp (-(t / 2 * ((m : ℝ) ^ 2 + size δ + size δ')) -
        t / 2 * ((rem (L1 + L2) δ m + rem (L1 + L2) δ' (-m) : ℤ) : ℝ) / N) := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hu : L1 + L2 ≤ up N := by unfold up; omega
    have hd : L1 + L2 ≤ down N := by unfold down; omega
    have hc : Fits (up N) (m, δ, δ').2.1 ∧ Fits (down N) (m, δ, δ').2.2 :=
      ⟨fits_mono hδ hu, fits_mono hδ' hd⟩
    rw [summand, ite_eq_left hc]
    have hcas := casimir_assemble_norm (up N) (down N) m δ δ'
    rw [up_down hN1, rows_size_int (fits_mono hδ hu), rows_size_int (fits_mono hδ' hd),
      rem_stable hδ hu, rem_stable hδ' hd] at hcas
    rw [hcas]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
    congr 1
    push_cast
    linear_combination (-(t / 2 * ((m : ℝ) ^ 2 + size δ + size δ'))) * hNN
  have h0 : Tendsto (fun N : ℕ =>
      t / 2 * ((rem (L1 + L2) δ m + rem (L1 + L2) δ' (-m) : ℤ) : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hc : Tendsto (fun _ : ℕ => -(t / 2 * ((m : ℝ) ^ 2 + size δ + size δ'))) atTop
      (𝓝 (-(t / 2 * ((m : ℝ) ^ 2 + size δ + size δ')))) := tendsto_const_nhds
  have h3 := hc.sub h0
  rw [sub_zero] at h3
  rw [limitTerm_eq]
  exact ((Real.continuous_exp.tendsto _).comp h3).congr'
    (eventually_atTop.mpr ⟨2 * (L1 + L2) + 1, fun N hN => (hev N hN).symm⟩)

/-- Migdal's sum converges to the sum of the limiting sector weights. -/
theorem torusZ_tendsto_sectors {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZ N t) atTop (𝓝 (∑' g, limitTerm t g)) := by
  have key : Tendsto (fun N => ∑' g, summand N t g) atTop (𝓝 (∑' g, limitTerm t g)) :=
    tendsto_tsum_of_dominated_convergence (majorant_summable ht) (summand_tendsto t)
      (eventually_atTop.mpr ⟨1, fun N hN g => summand_le hN ht g⟩)
  exact key.congr' (eventually_atTop.mpr ⟨1, fun N hN => (torusZ_eq hN t).symm⟩)

/-- At every finite `N` Migdal's sum converges. -/
theorem torusZ_summable {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    Summable fun w : Weight N => Real.exp (-(t / (2 * N) * casimir N w.1)) := by
  have hs : Summable (summand N t) :=
    Summable.of_norm_bounded (majorant_summable ht) (summand_le hN ht)
  exact (hs.comp_injective (sectorMap_injective hN)).congr fun w => summand_sectorMap hN t w

theorem limit_tsum {t : ℝ} (ht : 0 < t) :
    ∑' g, limitTerm t g = (∑' m : ℤ, Winding.fluxWeight t m) *
      (∑' δ : Diagram, Real.exp (-(t / 2)) ^ size δ) ^ 2 := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hx0 hx1
  have hdn : Summable fun δ : Diagram => ‖Real.exp (-(t / 2)) ^ size δ‖ :=
    hd.congr fun δ => (Real.norm_of_nonneg (pow_nonneg hx0 _)).symm
  have hf : Summable fun m : ℤ => ‖Winding.fluxWeight t m‖ :=
    (Winding.fluxWeight_summable ht).congr fun m =>
      (Real.norm_of_nonneg (Winding.fluxWeight_pos t m).le).symm
  have hp : Summable fun p : Diagram × Diagram =>
      ‖Real.exp (-(t / 2)) ^ size p.1 * Real.exp (-(t / 2)) ^ size p.2‖ :=
    (hd.mul_of_nonneg hd (fun _ => pow_nonneg hx0 _) (fun _ => pow_nonneg hx0 _)).congr fun p =>
      (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx0 _))).symm
  rw [sq, tsum_mul_tsum_of_summable_norm hdn hdn, tsum_mul_tsum_of_summable_norm hf hp]
  rfl

/-! ## Diagrams, partitions and covering maps -/

theorem size_eq (δ : Diagram) : size δ = ((Finsupp.toMultiset δ).map (· + 1)).sum := by
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun a n => n • a) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), size]
  simp only [smul_eq_mul]

/-- The diagrams with `n` boxes correspond to the partitions of `n`: the parts are the column
heights. -/
def fiberEquiv (n : ℕ) : size ⁻¹' {n} ≃ Nat.Partition n where
  toFun δ := ⟨(Finsupp.toMultiset δ.1).map (· + 1), fun {i} hi => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hi
      omega, by
      rw [← size_eq]
      exact δ.2⟩
  invFun p := ⟨Multiset.toFinsupp (p.parts.map (· - 1)), by
      show size _ = n
      rw [size_eq, Multiset.toFinsupp_toMultiset, Multiset.map_map]
      refine (congrArg Multiset.sum ((Multiset.map_congr rfl fun i hi => ?_).trans
        (Multiset.map_id _))).trans p.parts_sum
      have := p.parts_pos hi
      simp only [Function.comp_apply, id]
      omega⟩
  left_inv δ := by
    apply Subtype.ext
    show Multiset.toFinsupp (((Finsupp.toMultiset δ.1).map (· + 1)).map (· - 1)) = δ.1
    rw [Multiset.map_map,
      show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id from funext fun i => by simp, Multiset.map_id]
    exact Multiset.toFinsupp_eq_iff.mpr rfl
  right_inv p := by
    apply Nat.Partition.ext
    show (Finsupp.toMultiset (Multiset.toFinsupp (p.parts.map (· - 1)))).map (· + 1) = p.parts
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    refine (Multiset.map_congr rfl fun i hi => ?_).trans (Multiset.map_id _)
    have := p.parts_pos hi
    simp only [Function.comp_apply, id]
    omega

/-- The generating function of the Young diagrams counts partitions. -/
theorem diagram_tsum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' δ : Diagram, x ^ size δ = ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * x ^ n := by
  rw [← ((diagram_summable h0 h1).hasSum.tsum_fiberwise size).tsum_eq]
  refine tsum_congr fun n => ?_
  show ∑' δ : size ⁻¹' {n}, x ^ size δ.1 = (Fintype.card (Nat.Partition n) : ℝ) * x ^ n
  have e : ∀ δ : size ⁻¹' {n}, x ^ size δ.1 = x ^ n := fun δ => by
    rw [show size δ.1 = n from δ.2]
  rw [tsum_congr e, tsum_const, Nat.card_congr (fiberEquiv n), Nat.card_eq_fintype_card,
    nsmul_eq_mul]

/-- The cycle type identifies the conjugacy classes of permutations with the partitions. -/
theorem card_conjClasses (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card (ConjClasses (Equiv.Perm α)) = Fintype.card (Nat.Partition (Fintype.card α)) := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun σ : Equiv.Perm α => σ.partition) fun a b h =>
      Equiv.Perm.partition_eq_of_isConj.mp h) ⟨?_, ?_⟩)
  · intro c₁ c₂ h
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective c₂
    have h' : a.partition = b.partition := h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr h')
  · intro p
    have hsplit : p.parts.filter (fun b => 2 ≤ b) + p.parts.filter (fun b => ¬ 2 ≤ b) =
        p.parts := Multiset.filter_add_not _ _
    have hone : ∀ b ∈ p.parts.filter (fun b => ¬ 2 ≤ b), b = 1 := fun b hb => by
      have h1 := p.parts_pos (Multiset.mem_filter.mp hb).1
      have h2 := (Multiset.mem_filter.mp hb).2
      omega
    have hr := Multiset.eq_replicate_card.mpr hone
    have hrsum : (p.parts.filter (fun b => ¬ 2 ≤ b)).sum =
        Multiset.card (p.parts.filter (fun b => ¬ 2 ≤ b)) := by
      rw [hr, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_one]
    have htot := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, p.parts_sum, hrsum] at htot
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff α
      (m := p.parts.filter (fun b => 2 ≤ b))).mpr
      ⟨by omega, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    refine ⟨ConjClasses.mk g, ?_⟩
    show g.partition = p
    apply Nat.Partition.ext
    have hcard : Multiset.card (p.parts.filter (fun b => ¬ 2 ≤ b)) =
        Fintype.card α - (p.parts.filter (fun b => 2 ≤ b)).sum := by omega
    rw [Equiv.Perm.parts_partition, hg, ← Equiv.Perm.sum_cycleType, hg, ← hcard, ← hr]
    exact hsplit

/-- The commuting pairs of permutations of `n` sheets number `p(n) · n!`. A commuting pair is a
homomorphism from the fundamental group `ℤ²` of the torus to the permutations of the sheets: the
monodromy of an `n`-sheeted covering map of the torus with labelled sheets. -/
theorem commuting_pairs (n : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} =
      Fintype.card (Nat.Partition n) * n ! := by
  rw [card_comm_eq_card_conjClasses_mul_card, card_conjClasses, Nat.card_perm, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The diagram sum is the sum over covering maps of the torus, each weighted by the inverse of its
number of automorphisms and by `x` per sheet. -/
theorem strings_tsum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' δ : Diagram, x ^ size δ = ∑' n : ℕ,
      (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} : ℝ) / n ! *
        x ^ n := by
  rw [diagram_tsum h0 h1]
  refine tsum_congr fun n => ?_
  rw [commuting_pairs, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-! ## The large-N limit -/

/-- As `N → ∞`, Migdal's partition function of U(N) on a torus converges to the U(1) flux sum
times the square of the partition generating function at `e^{-t/2}`. -/
theorem torusZ_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZ N t) atTop
      (𝓝 ((∑' m : ℤ, Winding.fluxWeight t m) *
        (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-(t / 2)) ^ n) ^ 2)) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← diagram_tsum hx0 hx1, ← limit_tsum ht]
  exact torusZ_tendsto_sectors ht

/-- **Gross–Taylor at leading order.** As `N → ∞`, the partition function of U(N) Yang–Mills
theory on a torus converges to the U(1) flux sum times the square of a sum over covering maps of
the torus: a theory of free strings with tension `λ/2`, in two orientations. -/
theorem gross_taylor {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZ N t) atTop
      (𝓝 ((∑' m : ℤ, Winding.fluxWeight t m) *
        (∑' n : ℕ, (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} :
          ℝ) / n ! * Real.exp (-(t / 2)) ^ n) ^ 2)) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← strings_tsum hx0 hx1, ← limit_tsum ht]
  exact torusZ_tendsto_sectors ht

end
end Theory.EuclideanWord.Strings
