import math.BellEnumeration

/-!
# A rational determinant formula for power moments of Bell scores

On the grid of measurement directions, take every quantized real linear
functional, without testing it for validity. The denominator is one plus
the even power sum of its scores on deterministic sign assignments. The
numerator is the same power of its score on the quantum Gram table.

All entries are rational. The Schur complement computes the reciprocal
of one plus the sum of these ratios. The added ones cover both the zero
functional and the trivial lower bound one for the Grothendieck constant.
-/

namespace Theory.BellMoments
open Matrix GrothendieckThree BellGrid BellEnumeration

section Gram

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The lower principal block of the score Gram matrix. -/
def block (D q : ι → ℚ) : Matrix ι ι ℚ :=
  diagonal D + replicateCol Unit q * replicateRow Unit q

/-- Columns with first row (1,q) and mutually orthogonal remaining
parts of squared lengths (0,D). -/
def matrix (D q : ι → ℚ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℚ :=
  fromBlocks 1 (replicateRow Unit q) (replicateCol Unit q) (block D q)

theorem det_matrix (D q : ι → ℚ) : (matrix D q).det = ∏ i, D i := by
  rw [matrix,det_fromBlocks_one₁₁,block,add_sub_cancel_right,det_diagonal]

theorem det_block (D q : ι → ℚ) (h : ∀ i, 0 < D i) :
    (block D q).det = (∏ i, D i) * (1 + ∑ i, q i ^ 2 / D i) := by
  let w : ι → ℚ := fun i => q i / D i
  have e : diagonal D * replicateCol Unit w = replicateCol Unit q := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact mul_div_cancel₀ (q i) (h i).ne'
  have he : block D q =
      diagonal D * (1 + replicateCol Unit w * replicateRow Unit q) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, e, block]
  rw [he,det_mul,det_diagonal,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,w,sq,← mul_div_assoc]

theorem det_ratio (D q : ι → ℚ) (h : ∀ i, 0 < D i) :
    (matrix D q).det / (block D q).det = (1 + ∑ i, q i ^ 2 / D i)⁻¹ := by
  have hD : 0 < ∏ i, D i := Finset.prod_pos (fun i _ => h i)
  rw [det_matrix,det_block _ _ h, ← one_div]
  simpa only [mul_one] using
    (mul_div_mul_left (1:ℚ) (1 + ∑ i, q i ^ 2 / D i) hD.ne')

end Gram

abbrev Label (N : ℕ) := Weights N (size N)
abbrev Assignment (N : ℕ) := Signs (size N)

/-- Classical score of a pair of sign assignments. -/
def classicalScore (N : ℕ) (W : Label N) (s : Assignment N) : ℚ :=
  pay N _ W (fun i j => sgn (s.1 i) * sgn (s.2 j))

def mass (N k : ℕ) (W : Label N) : ℚ :=
  1 + ∑ s : Assignment N, (classicalScore N W s ^ k)^2

def signal (N k : ℕ) (W : Label N) : ℚ := pay N _ W (gram N) ^ k

def weight (N k : ℕ) (W : Label N) : ℚ := signal N k W ^ 2 / mass N k W

def total (N k : ℕ) : ℚ := 1 + ∑ W : Label N, weight N k W

theorem mass_pos (N k : ℕ) (W : Label N) : 0 < mass N k W := by
  unfold mass
  positivity

theorem weight_nonneg (N k : ℕ) (W : Label N) : 0 ≤ weight N k W :=
  div_nonneg (sq_nonneg _) (mass_pos _ _ _).le

theorem total_ge (N k : ℕ) : 1 ≤ total N k := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun W _ => weight_nonneg N k W)

/-- The quantity under the positive (2k)-th root. -/
noncomputable def quotient (N k : ℕ) : ℚ :=
  (matrix (mass N k) (signal N k)).det / (block (mass N k) (signal N k)).det

theorem quotient_eq (N k : ℕ) : quotient N k = (total N k)⁻¹ :=
  det_ratio _ _ (mass_pos N k)

theorem dets_positive (N k : ℕ) :
    0 < (matrix (mass N k) (signal N k)).det ∧
    0 < (block (mass N k) (signal N k)).det := by
  rw [det_matrix, det_block _ _ (mass_pos N k)]
  have hm : 0 < ∏ W, mass N k W := Finset.prod_pos fun W _ => mass_pos _ _ _
  exact ⟨hm, mul_pos hm (zero_lt_one.trans_le (total_ge N k))⟩

end Theory.BellMoments
