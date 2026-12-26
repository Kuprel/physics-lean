import math.EuclideanWordStrings

/-!
# The content of a Young diagram and transposition

The box in row `i` and column `j` of a Young diagram has content `j - i`, and the content `c(λ)` of
a diagram is the sum over its boxes. In the `1/N` expansion of Migdal's torus partition function
the content enters through the part of the Casimir that stays bounded as rows are added: row 7l's
`rem K δ 0` is twice the content (`rem_eq_content`), for every number of rows `K` that fits the
diagram.

Transposing a diagram exchanges rows and columns, so it keeps the number of boxes and reverses the
sign of the content. This file builds the transpose of a diagram in row 7l's encoding by column
heights: the transpose has as many columns of height `h` as the diagram has rows of length `h`.
The proof identifies the boxes of the transpose with the mirror images of the boxes of the diagram
(`lt_colLen_iff`). It follows that the transpose is an involution (`transpose_transpose`), that it
keeps the size (`size_transpose`) and that it negates the content (`content_transpose`). Hence a
sum over pairs of diagrams of a function that changes sign under transposing both diagrams
vanishes (`tsum_eq_zero_of_transpose`); this removes the `1/N` term of the expansion.

The bound `|c(λ)| ≤ |λ|²` (`abs_content_le`) controls the content uniformly. Not proved here: any
closed form for sums of contents over diagrams.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Finset

/-! ## Rows and boxes -/

/-- A diagram with `n` boxes has at most `n` rows. -/
theorem fits_size (δ : Diagram) : Fits (size δ) δ := by
  intro j hj
  by_contra h
  have hle : δ j * (j + 1) ≤ size δ :=
    Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h)
  have h1 : 1 ≤ δ j := Nat.pos_of_ne_zero h
  have h2 : 1 * (j + 1) ≤ δ j * (j + 1) := Nat.mul_le_mul_right _ h1
  omega

/-- Each row of a diagram is at most its number of boxes. -/
theorem row_le_size {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (i : ℕ) : row K δ i ≤ size δ := by
  calc row K δ i ≤ row K δ 0 := row_anti K δ (Nat.zero_le i)
    _ = ∑ j ∈ range K, δ j := by rw [row, Finset.range_eq_Ico]
    _ ≤ ∑ j ∈ range K, δ j * (j + 1) :=
        Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    _ = size δ := (size_fits hδ).symm

theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] {r S : ℕ} (h : r ≤ S) (g : ℕ → M) :
    ∑ j ∈ range S, (if j < r then g j else 0) = ∑ j ∈ range r, g j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h' => h'.2
  · exact fun h' => ⟨by omega, h'⟩

/-! ## The content -/

/-- The content of a Young diagram: the sum over its boxes of the column index minus the row
index. Row `i` of the diagram `δ` has `row (size δ) δ i` boxes, in the columns `0, 1, 2, …`. -/
def content (δ : Diagram) : ℤ :=
  ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)

theorem two_mul_sum_range (r : ℕ) (i : ℤ) :
    2 * ∑ j ∈ range r, ((j : ℤ) - i) = r * ((r : ℤ) - 1 - 2 * i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `rem K δ 0` is twice the sum over the boxes in the first `K` rows. -/
theorem rem_zero_eq (K : ℕ) (δ : Diagram) :
    rem K δ 0 = 2 * ∑ i ∈ range K, ∑ j ∈ range (row K δ i), ((j : ℤ) - i) := by
  rw [rem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_mul_sum_range]
  ring

/-- The part of the Casimir of row 7l that stays bounded as rows are added is twice the content,
for every number of rows that fits the diagram. -/
theorem rem_eq_content {K : ℕ} {δ : Diagram} (hδ : Fits K δ) : rem K δ 0 = 2 * content δ := by
  rw [content, ← rem_zero_eq]
  rcases le_total K (size δ) with h | h
  · exact (rem_stable hδ h 0).symm
  · exact rem_stable (fits_size δ) h 0

/-- The content of a diagram with `n` boxes is at most `n²` in absolute value. -/
theorem abs_content_le (δ : Diagram) : |content δ| ≤ (size δ : ℤ) ^ 2 := by
  have hS := rows_size_int (fits_size δ)
  unfold content
  calc |∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)|
      ≤ ∑ i ∈ range (size δ), |∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), |(j : ℤ) - i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), (size δ : ℤ) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        have hr := row_le_size (fits_size δ) i
        rw [abs_le]
        constructor <;> omega
    _ = ∑ i ∈ range (size δ), (row (size δ) δ i : ℤ) * size δ :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (size δ : ℤ) ^ 2 := by rw [← Finset.sum_mul, hS, sq]

/-! ## Columns and the transpose -/

/-- The length of column `j`: the number of rows, among the first `K`, longer than `j`. -/
def colLen (K : ℕ) (δ : Diagram) (j : ℕ) : ℕ := ((range K).filter fun i => j < row K δ i).card

theorem colLen_succ_le (K : ℕ) (δ : Diagram) (j : ℕ) : colLen K δ (j + 1) ≤ colLen K δ j := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by omega⟩

theorem colLen_le (K : ℕ) (δ : Diagram) (j : ℕ) : colLen K δ j ≤ K :=
  (Finset.card_filter_le _ _).trans (Finset.card_range K).le

theorem colLen_eq_zero {K j : ℕ} {δ : Diagram} (hδ : Fits K δ) (hj : size δ ≤ j) :
    colLen K δ j = 0 := by
  rw [colLen, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have := row_le_size hδ i
  omega

/-- Column `i` has more than `j` boxes exactly when row `j` has more than `i` boxes: both say
that the box in row `j` and column `i` belongs to the diagram. -/
theorem lt_colLen_iff {K : ℕ} {δ : Diagram} {i j : ℕ} :
    j < colLen K δ i ↔ i < row K δ j := by
  constructor
  · intro h
    by_contra hij
    have hsub : (range K).filter (fun i' => i < row K δ i') ⊆ range j := by
      intro i' hi'
      rw [Finset.mem_filter, Finset.mem_range] at hi'
      rw [Finset.mem_range]
      by_contra h'
      have := row_anti K δ (not_lt.mp h')
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold colLen at h
    omega
  · intro h
    have hjK : j < K := by
      by_contra h'
      rw [row_of_le δ (not_lt.mp h')] at h
      omega
    have hsub : range (j + 1) ⊆ (range K).filter (fun i' => i < row K δ i') := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have := row_anti K δ (show i' ≤ j by omega)
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold colLen
    omega

/-- The diagram whose rows are the columns of `δ`, read with `K` rows. -/
def transposeAt (K : ℕ) (δ : Diagram) : Diagram := diffs K fun j => (colLen K δ j : ℤ)

theorem transposeAt_fits (K : ℕ) (δ : Diagram) : Fits K (transposeAt K δ) := diffs_fits _ _

/-- The rows of the transpose are the columns of the diagram. -/
theorem row_transposeAt {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (hK : size δ ≤ K) (i : ℕ) :
    row K (transposeAt K δ) i = colLen K δ i := by
  by_cases hi : i ≤ K
  · have h : (row K (transposeAt K δ) i : ℤ) = (colLen K δ i : ℤ) - (colLen K δ K : ℤ) :=
      row_diffs (fun j => (colLen K δ j : ℤ))
        (fun j _ _ => by
          show (colLen K δ (j + 1) : ℤ) ≤ colLen K δ j
          exact_mod_cast colLen_succ_le K δ j) hi
    rw [colLen_eq_zero hδ hK, Nat.cast_zero, sub_zero] at h
    exact_mod_cast h
  · have hi' : K ≤ i := (not_le.mp hi).le
    rw [row_of_le _ hi', colLen_eq_zero hδ (hK.trans hi')]

/-- Summing over the boxes of the transpose is summing over the mirror images of the boxes. -/
theorem sum_colLen_swap {M : Type*} [AddCommMonoid M] {K : ℕ} {δ : Diagram} (hδ : Fits K δ)
    (hK : size δ ≤ K) (f : ℕ → ℕ → M) :
    ∑ i ∈ range K, ∑ j ∈ range (colLen K δ i), f i j =
      ∑ j ∈ range K, ∑ i ∈ range (row K δ j), f i j := by
  calc ∑ i ∈ range K, ∑ j ∈ range (colLen K δ i), f i j
      = ∑ i ∈ range K, ∑ j ∈ range K, (if j < colLen K δ i then f i j else 0) :=
        Finset.sum_congr rfl fun i _ => (sum_range_ite_lt (colLen_le K δ i) _).symm
    _ = ∑ i ∈ range K, ∑ j ∈ range K, (if i < row K δ j then f i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i < row K δ j
        · rw [ite_eq_left h, ite_eq_left (lt_colLen_iff.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (lt_colLen_iff.mp h'))]
    _ = ∑ j ∈ range K, ∑ i ∈ range K, (if i < row K δ j then f i j else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ range K, ∑ i ∈ range (row K δ j), f i j :=
        Finset.sum_congr rfl fun j _ =>
          sum_range_ite_lt ((row_le_size hδ j).trans hK) _

theorem size_transposeAt {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (hK : size δ ≤ K) :
    size (transposeAt K δ) = size δ := by
  rw [← rows_size (transposeAt_fits K δ), ← rows_size hδ]
  have h := sum_colLen_swap hδ hK (fun _ _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => row_transposeAt hδ hK i

/-- The transpose of a Young diagram: its columns are the rows of `δ`. -/
def transpose (δ : Diagram) : Diagram := transposeAt (size δ) δ

theorem row_transpose (δ : Diagram) (i : ℕ) :
    row (size δ) (transpose δ) i = colLen (size δ) δ i :=
  row_transposeAt (fits_size δ) le_rfl i

/-- Transposing keeps the number of boxes. -/
theorem size_transpose (δ : Diagram) : size (transpose δ) = size δ :=
  size_transposeAt (fits_size δ) le_rfl

/-- Transposing reverses the sign of the content. -/
theorem content_transpose (δ : Diagram) : content (transpose δ) = -content δ := by
  unfold content
  rw [size_transpose]
  calc ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) (transpose δ) i), ((j : ℤ) - i)
      = ∑ i ∈ range (size δ), ∑ j ∈ range (colLen (size δ) δ i), ((j : ℤ) - i) :=
        Finset.sum_congr rfl fun i _ => by rw [row_transpose]
    _ = ∑ j ∈ range (size δ), ∑ i ∈ range (row (size δ) δ j), ((j : ℤ) - i) :=
        sum_colLen_swap (fits_size δ) le_rfl _
    _ = -∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Two diagrams with the same rows are equal. -/
theorem diagram_eq_of_rows {K : ℕ} {δ δ' : Diagram} (h1 : Fits K δ) (h2 : Fits K δ')
    (h : ∀ i, row K δ i = row K δ' i) : δ = δ' := by
  ext j
  by_cases hj : j < K
  · have a := row_succ δ hj
    have b := row_succ δ' hj
    rw [h j, h (j + 1)] at a
    omega
  · rw [h1 j (not_lt.mp hj), h2 j (not_lt.mp hj)]

/-- Transposing twice gives back the diagram. -/
theorem transpose_transpose (δ : Diagram) : transpose (transpose δ) = δ := by
  have hT := size_transpose δ
  have hf1 : Fits (size δ) (transpose (transpose δ)) := by
    have h := fits_size (transpose (transpose δ))
    rwa [size_transpose, size_transpose] at h
  refine diagram_eq_of_rows hf1 (fits_size δ) fun i => ?_
  have h1 : row (size δ) (transpose (transpose δ)) i = colLen (size δ) (transpose δ) i := by
    have h := row_transpose (transpose δ) i
    rwa [hT] at h
  rw [h1]
  unfold colLen
  have h2 : (range (size δ)).filter (fun i' => i < row (size δ) (transpose δ) i') =
      range (row (size δ) δ i) := by
    ext i'
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, row_transpose, lt_colLen_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le h (row_le_size (fits_size δ) i), h⟩
  rw [h2, Finset.card_range]

/-- Transposition as a permutation of the Young diagrams. -/
def transposeEquiv : Diagram ≃ Diagram :=
  Function.Involutive.toPerm transpose transpose_transpose

/-- A sum over pairs of diagrams of a function that changes sign when both diagrams are transposed
vanishes. -/
theorem tsum_eq_zero_of_transpose {f : Diagram × Diagram → ℝ}
    (hf : ∀ d, f (transpose d.1, transpose d.2) = -f d) : ∑' d, f d = 0 := by
  have h := (transposeEquiv.prodCongr transposeEquiv).tsum_eq f
  have h2 : ∑' d, f ((transposeEquiv.prodCongr transposeEquiv) d) = -∑' d, f d := by
    rw [← tsum_neg]
    exact tsum_congr fun d => hf d
  linarith

end
end Theory.EuclideanWord.Strings
