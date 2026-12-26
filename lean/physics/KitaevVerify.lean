import math.KitaevVerify
import physics.KitaevCheck

/-!
# Correctness of the finite Kitaev tests

Relate integer row indices to the bit strings in the target. Identify
the charge, the three anticommutation tests, and the two translates of
the boundary correction in the same ordering. The final test verifies
a Gram decomposition with a remainder bounded entry by entry.
-/

set_option autoImplicit false

namespace Theory.KitaevCheck
open Matrix Filter Set ManyBitPauli Kitaev
  KitaevBound KitaevLimit KitaevBlock KitaevPacking
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
open Qubit (σx σz)
noncomputable section

variable {n k : ℕ}

def matrix (n : ℕ) (b : Code) : Register n := readout n (fun i => value (b i))

theorem matrix_apply (b : Code) (x y : Bits n) :
    matrix n b x y = (value (b (idx x)) (idx y) : ℂ) := rfl

/-! ## Interpretation of the tests -/

variable {A : Rows} {C : Endpoint} {t : ℤ}

theorem mirror_eq {X : Rows} {d i j : ℕ} :
    mirror d X i j = true ↔ digit (X.fwd i) j < 2*bias ∧
      digit (X.fwd i) j = digit (X.rev i) (d-1-j) := by
  simp [mirror]

theorem a_spec (h : testA k A = true) (i j : ℕ) (hi : i < dim k) (hj : j < dim k) :
    mirror (dim k) A i j = true ∧ A.entry i j = A.entry j i ∧
    A.entry (flip i) j = -A.entry i (flip j) ∧
    phase (k+1) i * A.entry i j = -(A.entry i j * phase (k+1) j) ∧
    phase k i * A.entry i j = -(A.entry i j * phase k j) := by
  simp only [testA, square_eq, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  exact h i hi j hj

theorem valid_a (h : testA k A = true) : A.Valid (dim k) :=
  fun i hi j hj => mirror_eq.mp (a_spec h i j hi hj).1

theorem matrix_herm {b : Code}
    (h : ∀ i < 2^n, ∀ j < 2^n, value (b i) j = value (b j) i) :
    (matrix n b)ᴴ = matrix n b := by
  ext x y
  rw [conjTranspose_apply, matrix_apply, matrix_apply, h _ (idx_lt y) _ (idx_lt x)]
  simp

theorem a_admissible (h : testA k A = true) : Admissible (matrix (k+1) A.fwd) := by
  have hs (x y : Bits (k+1)) := a_spec h _ _ (idx_lt x) (idx_lt y)
  constructor
  · exact matrix_herm fun i hi j hj => (a_spec h i j hi hj).2.1
  · rw [parity_diag]
    ext x y
    rw [diagonal_mul, Matrix.neg_apply, mul_diagonal, matrix_apply]
    have he := (hs x y).2.2.2.1
    simpa only [Int.cast_mul, Int.cast_neg, Rows.entry] using congrArg (Int.cast (R := ℂ)) he
  · ext x y
    rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [entry_toggle x, entry_toggle' _ y, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [matrix_apply, matrix_apply, idx_toggle, idx_toggle]
    have he := (hs x y).2.2.1
    simpa only [Int.cast_neg, Rows.entry] using congrArg (Int.cast (R := ℂ)) he
  · rw [prior_diag]
    ext x y
    rw [diagonal_mul, Matrix.neg_apply, mul_diagonal, matrix_apply]
    have he := (hs x y).2.2.2.2
    simpa only [Int.cast_mul, Int.cast_neg, Rows.entry] using congrArg (Int.cast (R := ℂ)) he

theorem data_spec (h : testData k t C = true) :
    (matrix k C.b)ᴴ = matrix k C.b ∧ C.gram.Valid (dim k) ∧
    (∀ i < dim k, ∀ j < dim k, digit (C.q i) j < 2*bias) ∧
    matrix (k+1) C.q = readout (k+1) (localQ t (k+1)) := by
  simp only [testData, Bool.and_eq_true, square_eq, beq_iff_eq, decide_eq_true_eq,
    and_assoc] at h
  refine ⟨matrix_herm h.1, fun i hi j hj => mirror_eq.mp (h.2 i hi j hj).1,
    fun i hi j hj => (h.2 i hi j hj).2.1, ?_⟩
  ext x y
  rw [matrix_apply, readout_apply, (h.2 _ (idx_lt x) _ (idx_lt y)).2.2]

theorem read_correction (B : Code) :
    readout (k+1) (correction k B) =
      back (matrix k B) 1 - front 1 (matrix k B) := by
  ext x y
  rw [readout_apply, correction, halfDim, idx_highest, idx_highest, idx_low, idx_low,
    idx_mod, idx_mod, idx_div, idx_div, Matrix.sub_apply, back_apply, front_apply,
    Matrix.one_apply, Matrix.one_apply]
  simp only [Fin.val_inj, matrix_apply, Int.cast_sub]
  split_ifs <;> simp <;> rfl

theorem mul_entry {b : Code} (hd : 2^n ≤ 128)
    (hb : ∀ i < 2^n, ∀ j < 2^n, digit (b i) j < 2*bias)
    (ha : A.Valid (2^n)) (x y : Bits n) :
    (matrix n b * (matrix n A.fwd)ᴴ) x y =
      (dot (2^n) (b (idx x)) (A.rev (idx y)) : ℂ) := by
  have hy : ∀ j < 2^n, digit (A.rev (idx y)) j < 2*bias := by
    intro j hj
    obtain ⟨hu, he⟩ := ha _ (idx_lt y) (2^n-1-j) (by omega)
    rwa [he, show 2^n-1-(2^n-1-j) = j by omega] at hu
  rw [Matrix.mul_apply, dot_eq (by positivity) hd (hb _ (idx_lt x)) hy,
    ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (number n), Int.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conjTranspose_apply, matrix_apply, matrix_apply, Int.cast_mul, number_val]
  simp only [star_intCast, value, (ha _ (idx_lt y) _ (idx_lt z)).2]

theorem read_target (hd : dim k ≤ 128) (ha : testA k A = true) (hc : testData k t C = true)
    {α : ℝ} (ht : 100000 * α = t) :
    readout (k+1) (target k A C) =
      (100000 : ℝ) • (bracket (block k α) (matrix (k+1) A.fwd) +
        (2 : ℝ) • (back (matrix k C.b) 1 - front 1 (matrix k C.b)) -
        (2 : ℝ) • (1 : Register (k+1))) := by
  obtain ⟨_, _, hq, hqeq⟩ := data_spec hc
  rw [q_eq k t α ht] at hqeq
  have hm := mul_entry (n := k+1) hd hq (valid_a ha)
  have hherm := (a_admissible ha).herm
  rw [hherm] at hm
  have hqherm : (matrix (k+1) C.q)ᴴ = matrix (k+1) C.q := by
    rw [hqeq, conjTranspose_smul, star_trivial, block_herm]
  rw [smul_sub, smul_add, ← bracket_scale, ← hqeq, smul_smul, smul_smul]
  rw [← read_correction]
  ext x y
  have hm' : (matrix (k+1) A.fwd * matrix (k+1) C.q) x y =
      (dot (dim k) (C.q (idx y)) (A.rev (idx x)) : ℂ) := by
    have hz := congrArg star (hm y x)
    rw [← conjTranspose_apply, conjTranspose_mul, hherm, hqherm, star_intCast] at hz
    exact hz
  rw [readout_apply, target, bracket, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
    hm, hm', Matrix.smul_apply, Matrix.smul_apply, readout_apply, Matrix.one_apply]
  simp only [(idx_inj _).eq_iff, dim, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

theorem gram_lower {P G : Register n} (hp : Pᴴ = P) (hd : 2^n ≤ 128)
    (herr : ∀ x y,
      ‖((scale : ℝ) • (P - (scale : ℝ) • (1 : Register n)) - G*Gᴴ) x y‖ ≤ (tolerance : ℝ)) :
    0 ≤ P := by
  let E := (scale : ℝ) • (P - (scale : ℝ) • (1 : Register n)) - G*Gᴴ
  have hh : Eᴴ = E := by
    unfold E
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      star_trivial, hp]
  have hb := entry_lower hh (Nat.cast_nonneg tolerance) herr
  have hc : ((2^n : ℕ) : ℝ) * (tolerance : ℝ) ≤ (scale : ℝ) * (scale : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))
    norm_num [scale, tolerance]
  have h₁ : -((scale : ℝ) * (scale : ℝ)) • (1 : Register n) ≤ E :=
    le_trans (smul_le_smul_of_nonneg_right (neg_le_neg hc) PosSemidef.one.nonneg) hb
  have h₂ := add_le_add h₁ (posSemidef_self_mul_conjTranspose G).nonneg
  rw [add_zero, neg_smul, show E + G*Gᴴ = (scale : ℝ) • (P - (scale : ℝ) • 1) from
      sub_add_cancel _ _, smul_sub, smul_smul, le_sub_iff_add_le, neg_add_cancel] at h₂
  exact le_of_smul_le_smul_left (by rw [smul_zero]; exact h₂) (show (0 : ℝ) < scale by
    norm_num [scale])

theorem testGram_correct (hd : dim k ≤ 128) (hc : testData k t C = true)
    (hg : testGram k A C = true)
    (hp : (readout (k+1) (target k A C))ᴴ = readout (k+1) (target k A C)) :
    0 ≤ readout (k+1) (target k A C) := by
  obtain ⟨_, hvalid, _, _⟩ := data_spec hc
  apply gram_lower (G := matrix (k+1) C.gram.fwd) hp hd
  intro x y
  simp only [testGram, square_eq, decide_eq_true_eq] at hg
  have h := hg _ (idx_lt x) _ (idx_lt y)
  have hd' := mul_entry (n := k+1) (b := C.gram.fwd) hd
    (fun i hi j hj => (hvalid i hi j hj).1) hvalid x y
  rw [Matrix.sub_apply, hd', Matrix.smul_apply, Matrix.sub_apply, readout_apply,
    Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_intCast]
  have hr : ∀ z : ℤ, z.natAbs ≤ tolerance → ‖(z : ℂ)‖ ≤ (tolerance : ℝ) := by
    intro z hz
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr hz
  have hz := hr _ h
  simp only [Int.cast_sub, Int.cast_mul, (idx_inj _).eq_iff] at hz
  split_ifs at hz ⊢ <;> simpa [dim] using hz

/-- Soundness of the integer checks at a single endpoint. -/
theorem endpoint_test (hd : dim k ≤ 128) (ha : testA k A = true)
    (hc : testData k t C = true) (hg : testGram k A C = true)
    {α : ℝ} (ht : 100000 * α = t) :
    Test α (matrix (k+1) A.fwd) (matrix k C.b) := by
  have he := read_target hd ha hc ht
  have hh : (readout (k+1) (target k A C))ᴴ = readout (k+1) (target k A C) := by
    have hb := (data_spec hc).1
    have had := (a_admissible ha).herm
    rw [he]
    simp only [bracket, conjTranspose_smul, star_trivial, conjTranspose_sub, conjTranspose_add,
      conjTranspose_mul, block_herm, had, back_star, front_star, hb, conjTranspose_one]
    abel_nf
  have hp := testGram_correct hd hc hg hh
  rw [he] at hp
  unfold Test
  rw [← sub_nonneg]
  exact le_of_smul_le_smul_left (by rw [smul_zero]; exact hp)
    (show (0 : ℝ) < 100000 by norm_num)

theorem certificate {lo hi : Endpoint} {p q : ℤ} {x y α : ℝ}
    (hd : dim k ≤ 128) (ha : testA k A = true)
    (hl : testData k p lo = true) (hl' : testGram k A lo = true)
    (hh : testData k q hi = true) (hh' : testGram k A hi = true)
    (hx : 100000 * x = p) (hy : 100000 * y = q) (hxy : x < y)
    (hα : α ∈ Icc 0 (1/2 : ℝ)) (h : α ∈ Icc x y) : 0 < densityE α :=
  interval_positive (a_admissible ha) (data_spec hl).1 (data_spec hh).1
    (endpoint_test hd ha hl hl' hx) (endpoint_test hd ha hh hh' hy) hxy hα h

end
end Theory.KitaevCheck
