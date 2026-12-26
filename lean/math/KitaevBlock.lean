import math.KitaevLimit

/-!
# A charge restricted to consecutive sites of the Kitaev chain

The cubic term at j reduces to a sign from sites before j and a bit flip
at j+1. This gives explicit formulas at either end of a block. An
admissible matrix anticommutes with the omitted terms, including the
ones crossing the two boundaries. The bracket therefore extends by the
identity when the block is enlarged at either end.
-/

set_option autoImplicit false
namespace Theory.KitaevBlock
open Matrix Filter Set ManyBitPauli Kitaev KitaevBound KitaevLimit
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ}

open Qubit (σx σy σz)

def peel (n : ℕ) : Bits (n+1) ≃ Fin 2 × Bits n where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by ext <;> simp

def trim (n : ℕ) : Bits (n+1) ≃ Bits n × Fin 2 where
  toFun x := (fun i => x i.castSucc, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by ext <;> simp

def front (U : BitMat) (A : Register n) : Register (n+1) :=
  (U ⊗ₖ A).submatrix (peel n) (peel n)

def back (A : Register n) (U : BitMat) : Register (n+1) :=
  (A ⊗ₖ U).submatrix (trim n) (trim n)

theorem front_apply (U : BitMat) (A : Register n) (x y : Bits (n+1)) :
    front U A x y = U (x 0) (y 0) * A (fun i => x i.succ) (fun i => y i.succ) := rfl

theorem back_apply (A : Register n) (U : BitMat) (x y : Bits (n+1)) :
    back A U x y = A (fun i => x i.castSucc) (fun i => y i.castSucc) *
      U (x (Fin.last n)) (y (Fin.last n)) := rfl

theorem front_back (U V : BitMat) (A : Register n) :
    front U (back A V) = back (front U A) V := by
  ext x y
  simp only [front_apply, back_apply, mul_assoc]
  rfl

theorem front_one : front 1 (1 : Register n) = 1 := by
  rw [front, one_kronecker_one, submatrix_one_equiv]

theorem back_one : back (1 : Register n) 1 = 1 := by
  rw [back, one_kronecker_one, submatrix_one_equiv]

theorem front_mul (U V : BitMat) (A B : Register n) :
    front U A * front V B = front (U*V) (A*B) := by
  unfold front
  rw [submatrix_mul_equiv, ← mul_kronecker_mul]

theorem back_mul (A B : Register n) (U V : BitMat) :
    back A U * back B V = back (A*B) (U*V) := by
  unfold back
  rw [submatrix_mul_equiv, ← mul_kronecker_mul]

theorem front_star (U : BitMat) (A : Register n) : (front U A)ᴴ = front Uᴴ Aᴴ := by
  rw [front, conjTranspose_submatrix, conjTranspose_kronecker]; rfl

theorem back_star (A : Register n) (U : BitMat) : (back A U)ᴴ = back Aᴴ Uᴴ := by
  rw [back, conjTranspose_submatrix, conjTranspose_kronecker]; rfl

theorem front_add (U : BitMat) (A B : Register n) :
    front U (A+B) = front U A + front U B := by
  ext; simp [front_apply, mul_add]

theorem back_add (A B : Register n) (U : BitMat) :
    back (A+B) U = back A U + back B U := by
  ext; simp [back_apply, add_mul]

theorem front_sub (U : BitMat) (A B : Register n) :
    front U (A-B) = front U A - front U B := by
  ext; simp [front_apply, mul_sub]

theorem back_sub (A B : Register n) (U : BitMat) :
    back (A-B) U = back A U - back B U := by
  ext; simp [back_apply, sub_mul]

theorem front_neg (U : BitMat) (A : Register n) : front U (-A) = -front U A := by
  ext; simp [front_apply]

theorem neg_front (U : BitMat) (A : Register n) : front (-U) A = -front U A := by
  ext; simp [front_apply]

theorem back_neg (A : Register n) (U : BitMat) : back (-A) U = -back A U := by
  ext; simp [back_apply]

theorem neg_back (A : Register n) (U : BitMat) : back A (-U) = -back A U := by
  ext; simp [back_apply]

theorem front_smul {R : Type} [SMul R ℂ] [SMulCommClass R ℂ ℂ]
    (r : R) (U : BitMat) (A : Register n) :
    front U (r • A) = r • front U A := by
  ext; simp only [front_apply, Matrix.smul_apply, mul_smul_comm]

theorem back_smul {R : Type} [SMul R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (A : Register n) (U : BitMat) :
    back (r • A) U = r • back A U := by
  ext; simp only [back_apply, Matrix.smul_apply, smul_mul_assoc]

theorem front_mono {A B : Register n} (h : A ≤ B) : front 1 A ≤ front 1 B := by
  rw [← sub_nonneg, ← front_sub, nonneg_iff_posSemidef]
  exact ((PosSemidef.one : (1 : BitMat).PosSemidef).kronecker
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).submatrix _

theorem back_mono {A B : Register n} (h : A ≤ B) : back A 1 ≤ back B 1 := by
  rw [← sub_nonneg, ← back_sub, nonneg_iff_posSemidef]
  exact ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).kronecker
    (PosSemidef.one : (1 : BitMat).PosSemidef)).submatrix _

theorem front_string (T : Fin (n+1) → BitMat) :
    piKron T = front (T 0) (piKron (fun i => T i.succ)) := by
  ext x y
  simp only [piKron_apply, front_apply, Fin.prod_univ_succ]

theorem back_string (T : Fin (n+1) → BitMat) :
    piKron T = back (piKron (fun i => T i.castSucc)) (T (Fin.last n)) := by
  ext x y
  simp only [piKron_apply, back_apply, Fin.prod_univ_castSucc]

theorem parity_front : parity (n+1) = front σz (parity n) := front_string _
theorem parity_back : parity (n+1) = back (parity n) σz := back_string _

theorem parity_zero : parity 0 = 1 := by
  unfold parity
  rw [show (fun _ : Fin 0 => σz) = fun _ => (1 : BitMat) by funext i; exact Fin.elim0 i]
  exact piKron_one

/-! ## The charge on a block

The linear summand at the last site is included. The cubic crossing
the right boundary is omitted. -/

def head (n : ℕ) : Register (n+1) := front σx 1

def prior (n : ℕ) : Register (n+1) := back (parity n) 1

def block (n : ℕ) (α : ℝ) : Register (n+1) :=
  lineQ (n+1) α + (1-α) • b (Fin.last n)

theorem major_zero (U : BitMat) : majorana (0 : Fin (n+1)) U = front U (1 : Register n) := by
  rw [majorana, front_string]
  simp [piKron_one]

theorem major_succ (i : Fin n) (U : BitMat) :
    majorana i.succ U = front σz (majorana i U) := by
  rw [majorana, front_string]
  simp [majorana]

theorem major_last (U : BitMat) : majorana (Fin.last n) U = back (parity n) U := by
  rw [majorana, back_string]
  simp [parity, Fin.castSucc_lt_last]

theorem major_cast (i : Fin n) (U : BitMat) :
    majorana i.castSucc U = back (majorana i U) 1 := by
  rw [majorana, back_string]
  simp [majorana, (Fin.castSucc_lt_last i).not_gt, (Fin.castSucc_lt_last i).ne']

theorem edge_succ (i j : Fin n) (α : ℝ) :
    edge α i.succ j.succ = front σz (edge α i j) := by
  simp only [edge, b, c, major_succ, front_add, front_smul, front_mul, sz_sq, one_mul]

theorem edge_cast (i j : Fin n) (α : ℝ) :
    edge α i.castSucc j.castSucc = back (edge α i j) 1 := by
  simp only [edge, b, c, major_cast, back_add, back_smul, back_mul, one_mul]

theorem cubic_on_one : Complex.I • (σx * σz * σy) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σz, Qubit.σy, Matrix.one_apply]

theorem front_scale_first (z : ℂ) (U : BitMat) (A : Register n) :
    front (z • U) A = z • front U A := by
  ext; simp only [front_apply, Matrix.smul_apply, smul_mul_assoc]

theorem edge_start (n : ℕ) (α : ℝ) :
    edge α (0 : Fin (n+2)) (0 : Fin (n+1)).succ =
      (1-α) • head (n+1) + α • front 1 (head n) := by
  simp only [edge, b, c, major_zero, major_succ, front_mul, one_mul, mul_one, head]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.coe_smul,
    mul_comm Complex.I, mul_smul, ← front_scale_first, cubic_on_one, Complex.coe_smul]

theorem edge_end (n : ℕ) (α : ℝ) :
    edge α (Fin.last n).castSucc (Fin.last (n+1)) =
      (1-α) • back (b (Fin.last n)) 1 + α • back (prior n) σx := by
  have h : Complex.I • (back (parity n) σx * parity (n+1) * back (parity n) σy) = prior n := by
    rw [parity_back, back_mul, parity_sq, back_mul, one_mul]
    have he (A : Register n) (U : BitMat) : Complex.I • back A U = back A (Complex.I • U) := by
      ext; simp only [back_apply, Matrix.smul_apply, mul_smul_comm]
    rw [he, cubic_on_one]
    rfl
  rw [edge, b, b, c, major_cast, major_cast, major_last, major_last, major_last,
    back_mul, back_mul, one_mul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.coe_smul, mul_comm Complex.I, mul_smul, ← back_smul Complex.I, h, Complex.coe_smul, b, major_last]

theorem term_succ (i : Fin n) (α : ℝ) :
    lineTerm α i.succ = front σz (lineTerm α i) := by
  by_cases h : i.val+1 < n
  · have hh : i.succ.val+1 < n+1 := by simp [h]
    rw [lineTerm, dite_eq_left hh, lineTerm, dite_eq_left h]
    exact edge_succ i ⟨i.val+1,h⟩ α
  · have hh : ¬ i.succ.val+1 < n+1 := by simp [h]
    rw [lineTerm, dite_eq_right hh, lineTerm, dite_eq_right h]
    ext; simp [front_apply]

theorem term_interior (i : Fin n) (α : ℝ) :
    lineTerm α i.castSucc.castSucc = back (lineTerm α i.castSucc) 1 := by
  have h : i.castSucc.val+1 < n+1 := by simp
  have h' : i.castSucc.castSucc.val+1 < n+2 := by simp
  rw [lineTerm, dite_eq_left h', lineTerm, dite_eq_left h]
  exact edge_cast i.castSucc ⟨i.castSucc.val+1,h⟩ α

theorem front_sum {ι : Type} [Fintype ι] (U : BitMat) (A : ι → Register n) :
    (∑ i, front U (A i)) = front U (∑ i, A i) := by
  ext; simp only [front_apply, Matrix.sum_apply, Finset.mul_sum]

theorem back_sum {ι : Type} [Fintype ι] (A : ι → Register n) (U : BitMat) :
    (∑ i, back (A i) U) = back (∑ i, A i) U := by
  ext; simp only [back_apply, Matrix.sum_apply, Finset.sum_mul]

theorem block_zero (α : ℝ) : block 0 α = (1-α) • head 0 := by
  have he : lineQ 1 α = 0 := by
    simp [lineQ, lineTerm]
  rw [block, he, zero_add (M := Register 1), b, show Fin.last 0 = 0 by rfl, major_zero]
  rfl

theorem block_front (n : ℕ) (α : ℝ) :
    block (n+1) α = (1-α) • head (n+1) + α • front 1 (head n) + front σz (block n α) := by
  have h : lineTerm α (0 : Fin (n+2)) = (1-α) • head (n+1) + α • front 1 (head n) := by
    rw [lineTerm, dite_eq_left (by simp)]
    exact edge_start n α
  rw [block, lineQ, Fin.sum_univ_succ, h]
  simp_rw [term_succ]
  rw [front_sum, block, lineQ, front_add, front_smul, ← add_assoc, b, b,
    show Fin.last (n+1) = (Fin.last n).succ by rfl, major_succ]

theorem line_back (n : ℕ) (α : ℝ) :
    lineQ (n+2) α = back (block n α) 1 + α • back (prior n) σx := by
  have h (m : ℕ) : lineTerm α (Fin.last m) = 0 := by simp [lineTerm]
  have he : lineTerm α (Fin.last n).castSucc =
      (1-α) • back (b (Fin.last n)) 1 + α • back (prior n) σx := by
    rw [lineTerm, dite_eq_left (by simp)]
    exact edge_end n α
  rw [lineQ, Fin.sum_univ_castSucc, h, add_zero, Fin.sum_univ_castSucc, he,
    block, lineQ, Fin.sum_univ_castSucc, h, add_zero]
  simp_rw [term_interior]
  rw [back_sum, back_add, back_smul]
  exact (add_assoc _ _ _).symm

theorem block_back (n : ℕ) (α : ℝ) :
    block (n+1) α = back (block n α) 1 + α • back (prior n) σx +
      (1-α) • back (parity (n+1)) σx := by
  rw [block, line_back, b, major_last]

theorem head_back (n : ℕ) : head (n+1) = back (head n) 1 := by
  rw [head, head, ← front_back, back_one]

theorem prior_front (n : ℕ) : prior (n+1) = front σz (prior n) := by
  rw [prior, prior, parity_front, front_back]

theorem block_herm (n : ℕ) (α : ℝ) : (block n α)ᴴ = block n α := by
  rw [block, conjTranspose_add, conjTranspose_smul, b_herm, line_herm, star_trivial]

/-- Twice the symmetric product of two operators. -/
def bracket (Q A : Register n) : Register n := Q*A + A*Q

theorem bracket_add (P Q A : Register n) :
    bracket (P+Q) A = bracket P A + bracket Q A := by
  simp only [bracket, add_mul, mul_add]; abel

theorem bracket_scale (r : ℝ) (Q A : Register n) :
    bracket (r • Q) A = r • bracket Q A := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_add]

theorem bracket_zero {Q A : Register n} (h : Q*A = -(A*Q)) : bracket Q A = 0 := by
  rw [bracket, h, neg_add_cancel]

/-- Oddness and the two boundary cancellations needed for the local test. -/
structure Admissible (A : Register (n+1)) : Prop where
  herm : Aᴴ = A
  anti : parity (n+1) * A = -(A * parity (n+1))
  incoming : head n * A = -(A * head n)
  outgoing : prior n * A = -(A * prior n)

variable {A : Register (n+1)}

theorem Admissible.right (h : Admissible A) : Admissible (back A 1) := by
  constructor
  · rw [back_star, h.herm, conjTranspose_one]
  · rw [parity_back, back_mul, back_mul, one_mul, mul_one, h.anti, back_neg]
  · rw [head_back, back_mul, back_mul, h.incoming, back_neg]
  · rw [prior, back_mul, back_mul, h.anti, back_neg]

theorem Admissible.left (h : Admissible A) : Admissible (front σz A) := by
  constructor
  · rw [front_star, h.herm, sz_herm]
  · rw [parity_front, front_mul, front_mul, h.anti, front_neg]
  · rw [head, front_mul, front_mul, one_mul, mul_one, sx_sz, neg_front]
  · rw [prior_front, front_mul, front_mul, h.outgoing, front_neg]

theorem Admissible.bracket_right (h : Admissible A) (α : ℝ) :
    bracket (lineQ (n+2) α) (back A 1) = back (bracket (block n α) A) 1 := by
  have hz : bracket (back (prior n) σx) (back A 1) = 0 := by
    apply bracket_zero
    rw [back_mul, back_mul, mul_one, one_mul, h.outgoing, back_neg]
  rw [line_back, bracket_add, bracket_scale, hz, smul_zero, add_zero]
  rw [bracket, back_mul, back_mul, one_mul, bracket, back_add]

theorem Admissible.block_right (h : Admissible A) (α : ℝ) :
    bracket (block (n+1) α) (back A 1) = back (bracket (block n α) A) 1 := by
  have hz : bracket (back (parity (n+1)) σx) (back A 1) = 0 := by
    apply bracket_zero
    rw [back_mul, back_mul, mul_one, one_mul, h.anti, back_neg]
  rw [block_back, ← line_back, bracket_add, h.bracket_right, bracket_scale, hz, smul_zero,
    add_zero]

theorem Admissible.block_left (h : Admissible A) (α : ℝ) :
    bracket (block (n+1) α) (front σz A) = front 1 (bracket (block n α) A) := by
  have hz : bracket (front 1 (head n)) (front σz A) = 0 := by
    apply bracket_zero
    rw [front_mul, front_mul, one_mul, mul_one, h.incoming, front_neg]
  rw [block_front, bracket_add, bracket_add, bracket_scale, bracket_scale,
    bracket_zero h.left.incoming, hz, smul_zero, smul_zero, zero_add, zero_add]
  rw [bracket, front_mul, front_mul, sz_sq, bracket, front_add]

/-- A local witness at a single interaction strength. -/
def Test (α : ℝ) (A : Register (n+1)) (B : Register n) : Prop :=
  (2 : ℝ) • (1 : Register (n+1)) ≤
    bracket (block n α) A + (2 : ℝ) • (back B 1 - front 1 B)

end
end Theory.KitaevBlock
