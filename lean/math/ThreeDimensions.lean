import Mathlib
import math.Counting
import math.Qubit
import math.Reversible

/-!
# Why the ball of a bit has three dimensions

Step 2 of the page shows that the states of a bit form a ball. Step 3 shows that the ball
has `2 ^ r - 1` dimensions for some whole number `r`. This file gives a reason for `r = 2`.
The reason is that two bits must be able to share a bit.

A bit is a ball of dimension `d = n + 1` with a pole `z`. A state of
two bits is a triple `(x, y, T)`: the state of the first bit, the state of the second bit,
and a table of correlations. Three assumptions are made about the set of such states.

* Probabilities of pairs of measurements are never negative.
* A rotation of either ball about its pole is an allowed change.
* The states that surely read "both 0 or both 1" form a bit themselves. This is the subspace conditions of the
  page applied to the pair.

The conclusion is `d ≤ 3`. With the counting of Step 3 it becomes `d = 3`.

The proof has an algebraic heart, `invariant_subspace_is_everything`. In dimension three
and above, a linear space of tables that is closed under rotations on both sides is either empty of
content or holds every table. A shared bit would need a set of tables of dimension `n`
inside a space of dimension `n * n`, and for `n ≥ 3` there is no such set. For `n = 2`
there is one, and it is the one the qubit uses. `mem_qubitShared_iff` identifies that
witness with the states of two qubits on the span of `00` and `11`.
-/

namespace Theory.ThreeDimensions

open Matrix

variable {n : ℕ}

/-! ## Rotations that we need by name -/

/-- A matrix is a rotation exactly when it keeps lengths and has determinant one. -/
theorem mem_rotations_iff {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔ Q * Qᵀ = 1 ∧ Q.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

/-- The transpose of a rotation is a rotation. -/
theorem transpose_mem_rotations {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_rotations_iff] at hQ ⊢
  refine ⟨?_, by rw [Matrix.det_transpose]; exact hQ.2⟩
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hQ.1

/-- The identity is a rotation. -/
theorem one_mem_rotations : (1 : Matrix (Fin n) (Fin n) ℝ) ∈
    Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_rotations_iff]; simp

/-- The mirror that flips the sign of coordinate `p`. It is not a rotation. -/
def mirror (p : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k => if k = p then -1 else 1

/-- The half turn in the plane of coordinates `p` and `q`. It flips both signs. -/
def halfTurn (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k => (if k = p then (-1 : ℝ) else 1) * (if k = q then -1 else 1)

theorem mirror_mul_transpose (p : Fin n) : mirror p * (mirror p)ᵀ = 1 := by
  rw [mirror, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  by_cases h : k = p <;> simp [h]

theorem det_mirror (p : Fin n) : (mirror p).det = -1 := by
  rw [mirror, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

/-- A half turn is a rotation. -/
theorem halfTurn_mem (p q : Fin n) :
    halfTurn p q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_rotations_iff]
  constructor
  · rw [halfTurn, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    split_ifs <;> norm_num
  · rw [halfTurn, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp

/-- With three coordinates or more, every coordinate has two others. -/
theorem exists_two_others (hn : 3 ≤ n) (i : Fin n) :
    ∃ p q : Fin n, p ≠ i ∧ q ≠ i ∧ p ≠ q := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
      · intro h
        have := congrArg Fin.val h
        simp at this <;> omega
  · by_cases h1 : i.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
        · intro h
          have := congrArg Fin.val h
          simp at this <;> omega
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;>
        · intro h
          have := congrArg Fin.val h
          simp at this <;> omega

/-- Half turns add up to the matrix that keeps coordinate `i` and deletes the rest. -/
theorem keep_eq_halfTurns {i p q : Fin n} (hp : p ≠ i) (hq : q ≠ i) (hpq : p ≠ q) :
    Matrix.diagonal (Pi.single i (1 : ℝ)) =
      (1 / 4 : ℝ) • (1 - halfTurn i p - halfTurn i q + halfTurn p q) := by
  ext a b
  simp only [halfTurn, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hi : a = i
    · subst hi
      simp [hp.symm, hq.symm]
      norm_num
    · by_cases hkp : a = p
      · subst hkp
        simp [hi, hpq]
      · by_cases hkq : a = q
        · subst hkq
          simp [hi, hkp]
        · simp [hi, hkp, hkq]
  · simp [hab]

/-! ## The algebraic heart -/

/-- Keeping row `i` and column `j` of a table leaves a single entry. -/
theorem keep_row_col (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Matrix.diagonal (Pi.single i (1 : ℝ)) * T * Matrix.diagonal (Pi.single j (1 : ℝ)) =
      Matrix.single i j (T i j) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : a = i
  · by_cases hb : b = j
    · subst ha
      subst hb
      simp
    · have hb' : ¬j = b := fun h => hb h.symm
      simp [Matrix.single, hb, hb']
  · have ha' : ¬i = a := fun h => ha h.symm
    simp [Matrix.single, ha, ha']

/-- For `3 ≤ n`, a linear space of tables closed under rotations from the left is closed under keeping one row. -/
theorem keep_row_mem (hn : 3 ≤ n) {𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯, R * T ∈ 𝒯)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ 𝒯) (i : Fin n) :
    Matrix.diagonal (Pi.single i (1 : ℝ)) * T ∈ 𝒯 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_others hn i
  rw [keep_eq_halfTurns hp hq hpq, Matrix.smul_mul, add_mul, sub_mul, sub_mul, one_mul]
  exact 𝒯.smul_mem _ (𝒯.add_mem (𝒯.sub_mem (𝒯.sub_mem hT (hL _ (halfTurn_mem i p) T hT))
    (hL _ (halfTurn_mem i q) T hT)) (hL _ (halfTurn_mem p q) T hT))

/-- For `3 ≤ n`, a linear space of tables closed under rotations from the right is closed under keeping one
column. -/
theorem keep_col_mem (hn : 3 ≤ n) {𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hR : ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯, T * S ∈ 𝒯)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ 𝒯) (j : Fin n) :
    T * Matrix.diagonal (Pi.single j (1 : ℝ)) ∈ 𝒯 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_others hn j
  rw [keep_eq_halfTurns hp hq hpq, Matrix.mul_smul, mul_add, mul_sub, mul_sub, mul_one]
  exact 𝒯.smul_mem _ (𝒯.add_mem (𝒯.sub_mem (𝒯.sub_mem hT (hR _ (halfTurn_mem j p) T hT))
    (hR _ (halfTurn_mem j q) T hT)) (hR _ (halfTurn_mem p q) T hT))

/-- The mirror across the plane at right angles to the diagonal `(1, 1, ..., 1)`. With
three coordinates or more, none of its entries is zero. -/
noncomputable def mixer (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if a = b then (1 : ℝ) else 0) - 2 / n

theorem mixer_mul_transpose (hn : n ≠ 0) : mixer n * (mixer n)ᵀ = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mixer, Matrix.of_apply, Matrix.one_apply]
  have key : ∀ c : Fin n,
      ((if a = c then (1 : ℝ) else 0) - 2 / n) * ((if b = c then (1 : ℝ) else 0) - 2 / n) =
        (if a = c then (if b = c then (1 : ℝ) else 0) else 0)
          - 2 / n * (if a = c then (1 : ℝ) else 0) - 2 / n * (if b = c then (1 : ℝ) else 0)
          + 2 / n * (2 / n) := by
    intro c
    split_ifs <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp
    field_simp
    ring
  · have hba : ¬b = a := fun h => hab h.symm
    simp [hab, hba]
    field_simp
    ring

theorem mixer_ne_zero (hn : 3 ≤ n) (a b : Fin n) : mixer n a b ≠ 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have h2 : (2 : ℝ) / n < 1 := by
    rw [div_lt_one hpos]
    linarith
  have h0 : (0 : ℝ) < 2 / n := by positivity
  simp only [mixer, Matrix.of_apply]
  split_ifs
  · exact ne_of_gt (by linarith)
  · exact ne_of_lt (by linarith)

/-- With three coordinates or more there is a rotation none of whose entries is zero. -/
theorem exists_rotation_no_zero_entry (hn : 3 ≤ n) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ a b, Q a b ≠ 0 := by
  have hn0 : n ≠ 0 := by omega
  have horth := mixer_mul_transpose hn0
  have hdet : (mixer n).det = 1 ∨ (mixer n).det = -1 := by
    have h := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  rcases hdet with h | h
  · exact ⟨mixer n, mem_rotations_iff.mpr ⟨horth, h⟩, mixer_ne_zero hn⟩
  · have m : Fin n := ⟨0, by omega⟩
    refine ⟨mixer n * mirror m, mem_rotations_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mirror m),
        mirror_mul_transpose, Matrix.one_mul, horth]
    · rw [Matrix.det_mul, h, det_mirror]
      norm_num
    · intro a b
      rw [mirror, Matrix.mul_diagonal]
      exact mul_ne_zero (mixer_ne_zero hn a b) (by split_ifs <;> norm_num)

/-- **The algebraic heart.** Take three dimensions or more. Let a set of square tables be
closed under sums and multiples, and under rotations applied from the left and from the
right. If it holds any table other than zero, it holds every table.

In two dimensions this fails. See `reflections_invariant` below. -/
theorem invariant_subspace_is_everything (hn : 3 ≤ n)
    (𝒯 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯, R * T ∈ 𝒯)
    (hR : ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ 𝒯, T * S ∈ 𝒯)
    (hne : 𝒯 ≠ ⊥) : 𝒯 = ⊤ := by
  obtain ⟨T, hT, hT0⟩ := (Submodule.ne_bot_iff 𝒯).mp hne
  obtain ⟨i, j, hij⟩ : ∃ i j, T i j ≠ 0 := by
    by_contra h
    exact hT0 (by ext a b; by_contra hab; exact h ⟨a, b, hab⟩)
  obtain ⟨Q, hQ, hQ0⟩ := exists_rotation_no_zero_entry hn
  have unit_mem : ∀ k l, Matrix.single k l (1 : ℝ) ∈ 𝒯 := by
    intro k l
    have h1 : Matrix.single i j (T i j) ∈ 𝒯 := by
      rw [← keep_row_col]
      exact keep_col_mem hn hR (keep_row_mem hn hL hT i) j
    have h2 : Q * Matrix.single i j (T i j) * Q ∈ 𝒯 := hR Q hQ _ (hL Q hQ _ h1)
    have h3 := keep_col_mem hn hR (keep_row_mem hn hL h2 k) l
    rw [keep_row_col] at h3
    have h4 : (Q * Matrix.single i j (T i j) * Q) k l = Q k i * T i j * Q j l := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_single_apply_same]
      · intro b _ hb
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [h4] at h3
    have h5 : Q k i * T i j * Q j l ≠ 0 := mul_ne_zero (mul_ne_zero (hQ0 k i) hij) (hQ0 j l)
    have h6 := 𝒯.smul_mem (Q k i * T i j * Q j l)⁻¹ h3
    rwa [Matrix.smul_single, smul_eq_mul, inv_mul_cancel₀ h5] at h6
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine 𝒯.sum_mem fun k _ => 𝒯.sum_mem fun l _ => ?_
  have h := 𝒯.smul_mem (M k l) (unit_mem k l)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at h

/-! ## Two bits -/

/-- Coordinates of a ball of dimension `n + 1`. The first runs along the pole. The other
`n` run across it. -/
abbrev Coord (n : ℕ) := Unit ⊕ Fin n

/-- A state of a pair of bits: the state of the first bit, the state of the second bit, and
the table of correlations between them. -/
abbrev Pair (n : ℕ) := (Coord n → ℝ) × (Coord n → ℝ) × Matrix (Coord n) (Coord n) ℝ

/-- The pole of the ball. It is the state "surely 0". Its opposite is "surely 1". -/
def pole (n : ℕ) : Coord n → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Four times the probability that the pair says yes to two measurements, one along `a`
on the first bit and one along `b` on the second. This is the rule of Step 2 for each bit.
local tomography lets it describe the pair. -/
def weight (ω : Pair n) (a b : Coord n → ℝ) : ℝ :=
  1 + a ⬝ᵥ ω.1 + b ⬝ᵥ ω.2.1 + a ⬝ᵥ (ω.2.2 *ᵥ b)

/-- The rotation of a ball about its pole that turns the other coordinates by `R`. -/
def aboutPole (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Coord n) (Coord n) ℝ :=
  Matrix.fromBlocks 1 0 0 R

/-- Turn the first ball by `R` and the second ball by `S`, each about its own pole. -/
def turn (R S : Matrix (Fin n) (Fin n) ℝ) : Pair n →ₗ[ℝ] Pair n where
  toFun ω := (aboutPole R *ᵥ ω.1, aboutPole S *ᵥ ω.2.1, aboutPole R * ω.2.2 * (aboutPole S)ᵀ)
  map_add' ω ω' := by
    simp [Matrix.mulVec_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c ω := by
    simp [Matrix.mulVec_smul]

/-- The shared bit: the states of the pair that never read "0 and 1" and never read
"1 and 0". They surely read "both 0" or "both 1". -/
def sharedBit (𝒮 : Set (Pair n)) : Set (Pair n) :=
  {ω | ω ∈ 𝒮 ∧ weight ω (pole n) (-pole n) = 0 ∧ weight ω (-pole n) (pole n) = 0}

theorem pole_dotProduct (x : Coord n → ℝ) : pole n ⬝ᵥ x = x (Sum.inl ()) := by
  simp [pole, dotProduct, Fintype.sum_sum_type]

theorem dotProduct_pole (x : Coord n → ℝ) : x ⬝ᵥ pole n = x (Sum.inl ()) := by
  rw [dotProduct_comm, pole_dotProduct]

theorem pole_dotProduct_pole : pole n ⬝ᵥ pole n = 1 := by
  rw [pole_dotProduct]
  rfl

theorem mulVec_pole (T : Matrix (Coord n) (Coord n) ℝ) (a : Coord n) :
    (T *ᵥ pole n) a = T a (Sum.inl ()) := by
  rw [Matrix.mulVec, dotProduct_pole]

theorem dotProduct_mulVec_swap {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (a b : ι → ℝ) :
    a ⬝ᵥ (T *ᵥ b) = b ⬝ᵥ (Tᵀ *ᵥ a) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- The shared bit, written out. The two conditions are the ones in the plain statement:
`1 + z·x - z·y - z·Tz = 0` and `1 - z·x + z·y - z·Tz = 0`, with `z` the pole. -/
theorem mem_sharedBit_iff {𝒮 : Set (Pair n)} {ω : Pair n} :
    ω ∈ sharedBit 𝒮 ↔ ω ∈ 𝒮 ∧
      1 + pole n ⬝ᵥ ω.1 - pole n ⬝ᵥ ω.2.1 - pole n ⬝ᵥ (ω.2.2 *ᵥ pole n) = 0 ∧
      1 - pole n ⬝ᵥ ω.1 + pole n ⬝ᵥ ω.2.1 - pole n ⬝ᵥ (ω.2.2 *ᵥ pole n) = 0 := by
  simp only [sharedBit, Set.mem_ofPred_eq, weight, neg_dotProduct, Matrix.mulVec_neg,
    dotProduct_neg]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, by linarith, by linarith⟩

/-! ## Steering -/

/-- Let `z` be a unit vector and let `z ⬝ᵥ v = c`. If no unit vector `a` has `a ⬝ᵥ v` below
`-c`, then `v` points along `z`. -/
theorem eq_smul_of_unit_bound {ι : Type*} [Fintype ι] (z v : ι → ℝ) (c : ℝ)
    (hz : z ⬝ᵥ z = 1) (hzv : z ⬝ᵥ v = c)
    (h : ∀ a : ι → ℝ, a ⬝ᵥ a = 1 → 0 ≤ c + a ⬝ᵥ v) : v = c • z := by
  by_cases hv : v = 0
  · subst hv
    have hc : c = 0 := by
      rw [← hzv]
      simp
    simp [hc]
  · have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne h0 fun h' => hv (dotProduct_self_eq_zero.mp h'.symm)
    obtain ⟨N, hN⟩ : ∃ N, N = Real.sqrt (v ⬝ᵥ v) := ⟨_, rfl⟩
    have hNpos : 0 < N := by
      rw [hN]
      exact Real.sqrt_pos.mpr hpos
    have hNN : N * N = v ⬝ᵥ v := by
      rw [hN]
      exact Real.mul_self_sqrt h0
    have ha : ((-N⁻¹) • v) ⬝ᵥ ((-N⁻¹) • v) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hNN]
      field_simp
    have h1 := h _ ha
    rw [smul_dotProduct, smul_eq_mul, ← hNN] at h1
    have hNc : N ≤ c := by
      have h2 : -N⁻¹ * (N * N) = -N := by
        field_simp
      linarith
    have hw : (v - c • z) ⬝ᵥ (v - c • z) = v ⬝ᵥ v - c * c := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hz, hzv, dotProduct_comm v z, hzv]
      simp only [smul_eq_mul]
      ring
    have hw0 : (v - c • z) ⬝ᵥ (v - c • z) = 0 := by
      apply le_antisymm
      · rw [hw, ← hNN]
        nlinarith
      · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hw0)

/-- Two bounds of the kind above split a pair of vectors. -/
theorem split_of_bounds {ι : Type*} [Fintype ι] (z x t : ι → ℝ) (s : ℝ)
    (hz : z ⬝ᵥ z = 1) (hx : z ⬝ᵥ x = s) (ht : z ⬝ᵥ t = 1)
    (hplus : ∀ a : ι → ℝ, a ⬝ᵥ a = 1 → 0 ≤ 1 + s + a ⬝ᵥ x + a ⬝ᵥ t)
    (hminus : ∀ a : ι → ℝ, a ⬝ᵥ a = 1 → 0 ≤ 1 - s + a ⬝ᵥ x - a ⬝ᵥ t) :
    x = s • z ∧ t = z := by
  have h1 : x + t = (1 + s) • z :=
    eq_smul_of_unit_bound z (x + t) (1 + s) hz (by rw [dotProduct_add, hx, ht]; ring)
      fun a ha => by
        rw [dotProduct_add]
        linarith [hplus a ha]
  have h2 : x - t = (1 - s) • (-z) :=
    eq_smul_of_unit_bound (-z) (x - t) (1 - s) (by rw [neg_dotProduct_neg, hz])
      (by rw [neg_dotProduct, dotProduct_sub, hx, ht]; ring)
      fun a ha => by
        rw [dotProduct_sub]
        linarith [hminus a ha]
  constructor
  · funext i
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e1 e2 ⊢
    linarith
  · funext i
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e1 e2
    linarith

/-- **Steering.** Take a state of the shared bit. Measuring one bit along the pole leaves
the other bit at a pole, with certainty. That is only possible if each bit, taken alone,
lies on the axis through the poles, and if the table of correlations leaves the pole in
place from both sides. -/
theorem sharedBit_facts {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    {ω : Pair n} (hω : ω ∈ sharedBit 𝒮) :
    ω.1 = (pole n ⬝ᵥ ω.1) • pole n ∧ ω.2.1 = (pole n ⬝ᵥ ω.1) • pole n ∧
      ω.2.2 *ᵥ pole n = pole n ∧ ω.2.2ᵀ *ᵥ pole n = pole n := by
  obtain ⟨hmem, e1, e2⟩ := hω
  obtain ⟨x, y, T⟩ := ω
  simp only [weight, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg] at e1 e2
  have hy : pole n ⬝ᵥ y = pole n ⬝ᵥ x := by linarith
  have hT : pole n ⬝ᵥ (T *ᵥ pole n) = 1 := by linarith
  have hT' : pole n ⬝ᵥ (Tᵀ *ᵥ pole n) = 1 := by
    rw [← dotProduct_mulVec_swap]
    exact hT
  have hneg : (-pole n) ⬝ᵥ (-pole n) = 1 := by rw [neg_dotProduct_neg, pole_dotProduct_pole]
  have A := split_of_bounds (pole n) x (T *ᵥ pole n) (pole n ⬝ᵥ x) pole_dotProduct_pole rfl hT
    (fun a ha => by
      have h := hP _ hmem a (pole n) ha pole_dotProduct_pole
      simp only [weight] at h
      linarith)
    (fun a ha => by
      have h := hP _ hmem a (-pole n) ha hneg
      simp only [weight, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg] at h
      linarith)
  have B := split_of_bounds (pole n) y (Tᵀ *ᵥ pole n) (pole n ⬝ᵥ x) pole_dotProduct_pole hy hT'
    (fun b hb => by
      have h := hP _ hmem (pole n) b pole_dotProduct_pole hb
      simp only [weight] at h
      rw [dotProduct_mulVec_swap] at h
      linarith)
    (fun b hb => by
      have h := hP _ hmem (-pole n) b hneg hb
      simp only [weight, neg_dotProduct] at h
      rw [dotProduct_mulVec_swap] at h
      linarith)
  exact ⟨A.1, B.1, A.2, B.2⟩

/-- The form of a state of the shared bit: both bits sit at height `s` on the axis, and
the table of correlations is `1` along the pole and `M` across it. -/
def shape (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Pair n :=
  (s • pole n, s • pole n, Matrix.fromBlocks 1 0 0 M)

/-- Every state of the shared bit has that form. -/
theorem sharedBit_shape {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    {ω : Pair n} (hω : ω ∈ sharedBit 𝒮) :
    ∃ (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ), ω = shape s M := by
  obtain ⟨h1, h2, h3, h4⟩ := sharedBit_facts hP hω
  obtain ⟨x, y, T⟩ := ω
  refine ⟨pole n ⬝ᵥ x, T.toBlocks₂₂, ?_⟩
  have h11 : T.toBlocks₁₁ = 1 := by
    ext u v
    have h := congrFun h3 (Sum.inl u)
    rw [mulVec_pole] at h
    simpa [Matrix.toBlocks₁₁, pole] using h
  have h12 : T.toBlocks₁₂ = 0 := by
    ext u j
    have h := congrFun h4 (Sum.inr j)
    rw [mulVec_pole] at h
    simpa [Matrix.toBlocks₁₂, pole] using h
  have h21 : T.toBlocks₂₁ = 0 := by
    ext i u
    have h := congrFun h3 (Sum.inr i)
    rw [mulVec_pole] at h
    simpa [Matrix.toBlocks₂₁, pole] using h
  have hT : T = Matrix.fromBlocks 1 0 0 T.toBlocks₂₂ := by
    calc T = Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ :=
          (Matrix.fromBlocks_toBlocks T).symm
      _ = Matrix.fromBlocks 1 0 0 T.toBlocks₂₂ := by rw [h11, h12, h21]
  exact Prod.ext h1 (Prod.ext h2 hT)

/-! ## Turning the two balls about their poles -/

theorem aboutPole_mulVec_pole (R : Matrix (Fin n) (Fin n) ℝ) :
    aboutPole R *ᵥ pole n = pole n := by
  funext a
  rw [mulVec_pole]
  rcases a with u | i
  · simp [aboutPole, pole]
  · simp [aboutPole, pole]

theorem aboutPole_transpose (R : Matrix (Fin n) (Fin n) ℝ) :
    (aboutPole R)ᵀ = aboutPole Rᵀ := by
  simp [aboutPole, Matrix.fromBlocks_transpose]

theorem aboutPole_mul_blocks (R S M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix Unit Unit ℝ) :
    aboutPole R * Matrix.fromBlocks A 0 0 M * (aboutPole S)ᵀ =
      Matrix.fromBlocks A 0 0 (R * M * Sᵀ) := by
  rw [aboutPole_transpose]
  simp [aboutPole, Matrix.fromBlocks_multiply]

theorem turn_apply (R S : Matrix (Fin n) (Fin n) ℝ) (ω : Pair n) :
    turn R S ω =
      (aboutPole R *ᵥ ω.1, aboutPole S *ᵥ ω.2.1, aboutPole R * ω.2.2 * (aboutPole S)ᵀ) :=
  rfl

/-- A turn keeps the form of a state of the shared bit. Only the table across the pole
changes. -/
theorem turn_shape (R S M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    turn R S (shape s M) = shape s (R * M * Sᵀ) := by
  rw [turn_apply]
  simp only [shape]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, aboutPole_mulVec_pole, aboutPole_mulVec_pole,
    aboutPole_mul_blocks]

/-- A triple of that form never reads "0 and 1" and never reads "1 and 0". -/
theorem weight_shape (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    weight (shape s M) (pole n) (-pole n) = 0 ∧ weight (shape s M) (-pole n) (pole n) = 0 := by
  have h : Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 M *ᵥ pole n = pole n :=
    aboutPole_mulVec_pole M
  constructor
  · simp only [weight, shape, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg,
      dotProduct_smul, h, pole_dotProduct_pole, smul_eq_mul]
    ring
  · simp only [weight, shape, neg_dotProduct, dotProduct_smul, h, pole_dotProduct_pole,
      smul_eq_mul]
    ring

/-- A table across the pole, placed in the space of pairs. -/
def across : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Pair n where
  toFun M := (0, 0, Matrix.fromBlocks 0 0 0 M)
  map_add' M N := by simp [Matrix.fromBlocks_add]
  map_smul' c M := by simp [Matrix.fromBlocks_smul]

theorem across_apply (M : Matrix (Fin n) (Fin n) ℝ) :
    across M = ((0 : Coord n → ℝ), (0 : Coord n → ℝ),
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 M) :=
  rfl

theorem across_injective : Function.Injective (across (n := n)) := by
  intro M N h
  rw [across_apply, across_apply] at h
  have h' := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  exact (Matrix.fromBlocks_inj.mp h').2.2.2

theorem turn_across (R S M : Matrix (Fin n) (Fin n) ℝ) :
    turn R S (across M) = across (R * M * Sᵀ) := by
  rw [turn_apply, across_apply, across_apply]
  simp only []
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero, aboutPole_mul_blocks]

/-- The general difference of two states of the shared bit: a change of height and a
change of the table across the pole. -/
def layout : ℝ × Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Pair n where
  toFun p := (p.1 • pole n, p.1 • pole n, Matrix.fromBlocks 0 0 0 p.2)
  map_add' p q := by simp [add_smul, Matrix.fromBlocks_add]
  map_smul' c p := by simp [mul_smul, Matrix.fromBlocks_smul]

theorem layout_apply (σ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    layout (σ, M) =
      (σ • pole n, σ • pole n, Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 M) :=
  rfl

theorem layout_zero_left (M : Matrix (Fin n) (Fin n) ℝ) : layout ((0 : ℝ), M) = across M := by
  rw [layout_apply, across_apply, zero_smul]

theorem fromBlocks_sub_across (M M' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 M - Matrix.fromBlocks 1 0 0 M' =
      Matrix.fromBlocks 0 0 0 (M - M') := by
  ext (u | i) (v | j) <;> simp

theorem shape_sub_shape (s s' : ℝ) (M M' : Matrix (Fin n) (Fin n) ℝ) :
    shape s M - shape s' M' = layout (s - s', M - M') := by
  simp only [shape, layout_apply, Prod.mk_sub_mk, sub_smul, fromBlocks_sub_across]

/-! ## The dimension count -/

/-- Differences of states of the shared bit all have the layout above. -/
theorem vectorSpan_sharedBit_le {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b) :
    vectorSpan ℝ (sharedBit 𝒮) ≤ LinearMap.range (layout (n := n)) := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro v ⟨ω₁, h₁, ω₂, h₂, rfl⟩
  obtain ⟨s₁, M₁, rfl⟩ := sharedBit_shape hP h₁
  obtain ⟨s₂, M₂, rfl⟩ := sharedBit_shape hP h₂
  exact LinearMap.mem_range.mpr ⟨(s₁ - s₂, M₁ - M₂), (shape_sub_shape s₁ s₂ M₁ M₂).symm⟩

/-- A turn about the poles carries the shared bit into itself. -/
theorem turn_mem_sharedBit {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {ω : Pair n} (hω : ω ∈ sharedBit 𝒮) :
    turn R S ω ∈ sharedBit 𝒮 := by
  obtain ⟨s, M, rfl⟩ := sharedBit_shape hP hω
  refine ⟨hL R hR S hS _ hω.1, ?_⟩
  rw [turn_shape]
  exact weight_shape s _

theorem turn_mem_vectorSpan {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    {R S : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {v : Pair n}
    (hv : v ∈ vectorSpan ℝ (sharedBit 𝒮)) : turn R S v ∈ vectorSpan ℝ (sharedBit 𝒮) := by
  have hle : (vectorSpan ℝ (sharedBit 𝒮)).map (turn R S) ≤ vectorSpan ℝ (sharedBit 𝒮) := by
    rw [vectorSpan_def, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, ⟨ω₁, h₁, ω₂, h₂, rfl⟩, rfl⟩
    show turn R S (ω₁ - ω₂) ∈ _
    rw [map_sub]
    exact Set.vsub_mem_vsub (turn_mem_sharedBit hP hL hR hS h₁)
      (turn_mem_sharedBit hP hL hR hS h₂)
  exact hle (Submodule.mem_map_of_mem hv)

/-- The tables across the pole that separate states of the shared bit. -/
def tables (𝒮 : Set (Pair n)) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  (vectorSpan ℝ (sharedBit 𝒮)).comap across

theorem tables_left {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ tables 𝒮, R * T ∈ tables 𝒮 := by
  intro R hR T hT
  have h := turn_mem_vectorSpan hP hL hR one_mem_rotations (Submodule.mem_comap.mp hT)
  rw [turn_across, Matrix.transpose_one, Matrix.mul_one] at h
  exact Submodule.mem_comap.mpr h

theorem tables_right {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮) :
    ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ T ∈ tables 𝒮, T * S ∈ tables 𝒮 := by
  intro S hS T hT
  have h := turn_mem_vectorSpan hP hL one_mem_rotations (transpose_mem_rotations hS)
    (Submodule.mem_comap.mp hT)
  rw [turn_across, Matrix.transpose_transpose, Matrix.one_mul] at h
  exact Submodule.mem_comap.mpr h

theorem finrank_tables_le (𝒮 : Set (Pair n)) :
    Module.finrank ℝ (tables 𝒮) ≤ Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) := by
  calc Module.finrank ℝ (tables 𝒮) = Module.finrank ℝ ((tables 𝒮).map across) :=
        (Submodule.equivMapOfInjective across across_injective (tables 𝒮)).finrank_eq
    _ ≤ Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) :=
        Submodule.finrank_mono (Submodule.map_comap_le across _)

/-- The height of the first bit on its axis, as a linear reading of a pair. -/
def height : Pair n →ₗ[ℝ] ℝ :=
  LinearMap.proj (Sum.inl ()) ∘ₗ LinearMap.fst ℝ (Coord n → ℝ) _

theorem height_layout (σ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : height (layout (σ, M)) = σ := by
  simp [height, layout, pole]

/-- The shared bit has at most one dimension more than its set of tables. The extra one is
the height. -/
theorem finrank_vectorSpan_le {𝒮 : Set (Pair n)}
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b) :
    Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) ≤ Module.finrank ℝ (tables 𝒮) + 1 := by
  have hinf : vectorSpan ℝ (sharedBit 𝒮) ⊓ LinearMap.ker (height (n := n)) ≤
      (tables 𝒮).map across := by
    rintro v ⟨hvD, hvK⟩
    obtain ⟨⟨σ, M⟩, rfl⟩ := vectorSpan_sharedBit_le hP hvD
    have hσ : σ = 0 := by
      rw [← height_layout σ M]
      exact hvK
    subst hσ
    rw [layout_zero_left] at hvD ⊢
    exact Submodule.mem_map_of_mem (Submodule.mem_comap.mpr hvD)
  have h1 : Module.finrank ℝ ↥(vectorSpan ℝ (sharedBit 𝒮) ⊔ LinearMap.ker (height (n := n))) +
      Module.finrank ℝ ↥(vectorSpan ℝ (sharedBit 𝒮) ⊓ LinearMap.ker (height (n := n))) =
      Module.finrank ℝ ↥(vectorSpan ℝ (sharedBit 𝒮)) +
        Module.finrank ℝ ↥(LinearMap.ker (height (n := n))) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have h2 : Module.finrank ℝ ↥(LinearMap.range (height (n := n))) +
      Module.finrank ℝ ↥(LinearMap.ker (height (n := n))) = Module.finrank ℝ (Pair n) :=
    LinearMap.finrank_range_add_finrank_ker _
  have h3 : Module.finrank ℝ (LinearMap.range (height (n := n))) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have h4 : Module.finrank ℝ ↥(vectorSpan ℝ (sharedBit 𝒮) ⊔ LinearMap.ker (height (n := n))) ≤
      Module.finrank ℝ (Pair n) := Submodule.finrank_le _
  have h5 : Module.finrank ℝ ↥(vectorSpan ℝ (sharedBit 𝒮) ⊓ LinearMap.ker (height (n := n))) ≤
      Module.finrank ℝ (tables 𝒮) :=
    (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le across (tables 𝒮))
  omega

/-! ## The theorem -/

/-- **Two bits that share a bit live in at most three dimensions.**

Let a bit be a ball of dimension `n + 1`, and let `𝒮` be any set of states of a pair of
bits. Assume three things.

* `hP`: for every state and every pair of measurements, one on each bit, the probability
  of two yes answers is not negative.
* `hL`: turning either ball about its pole, by any rotation, carries states to states.
* `hSubspace`: the states that surely read "both 0 or both 1" span exactly as many dimensions as
  a bit has, namely `n + 1`. This is the subspace conditions for the pair.

Then `n + 1 ≤ 3`. -/
theorem interacting_bits_force_three_dimensions (𝒮 : Set (Pair n))
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1) :
    n + 1 ≤ 3 := by
  by_contra hcon
  have hn : 3 ≤ n := by omega
  have hlow := finrank_vectorSpan_le hP
  have hup := finrank_tables_le 𝒮
  have hne : tables 𝒮 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hlow
    omega
  have htop := invariant_subspace_is_everything hn (tables 𝒮) (tables_left hP hL)
    (tables_right hP hL) hne
  have hcard : Module.finrank ℝ (tables 𝒮) = n * n := by
    rw [htop, finrank_top, Module.finrank_matrix]
    simp
  have h3n : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- Counting allows the dimensions `2 ^ r - 1`. Among them, only three lies between two
and three. -/
theorem three_of_counting {d r : ℕ} (h3 : d ≤ 3) (h2 : 2 ≤ d) (hr : d + 1 = 2 ^ r) :
    d = 3 ∧ r = 2 := by
  have hr2 : r = 2 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r <;> omega
    · rcases Nat.lt_or_ge r 3 with h' | h'
      · omega
      · have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h'
        omega
  subst hr2
  constructor
  · omega
  · rfl

/-- The pole, as the last coordinate of a `d`-dimensional ball. -/
def axis (d : ℕ) : Fin d → ℝ := fun i => if i.val + 1 = d then 1 else 0

/-- **At least two dimensions.** A continuous family of rotations that starts at doing
nothing and sends the pole to its opposite cannot live on a line. A line is the classical
bit, and Step 1 says that bit cannot flip smoothly. -/
theorem two_le_of_smooth_flip {d : ℕ} (hd : 0 < d) (R : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : ∀ i j, Continuous fun t => R t i j) (h0 : R 0 = 1)
    (hflip : (R 1).mulVec (axis d) = -axis d) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  have hne := Reversible.no_smooth_flip_line R hR (hcont 0 0) h0 1
  have hentry : R 1 0 0 = -1 := by
    have h := congr_fun hflip 0
    simp [axis, Matrix.mulVec, dotProduct] at h
    linarith
  exact hne hentry

/-- **The bit has three dimensions.** The ball admits a continuous flip of its pole, so
Step 1 says it is not the classical bit and the dimension is at least two. The link forces
the dimension to be at most three. The counting of Step 3 then leaves only three, with
`r = 2`.

The path `R` is a free hypothesis here, not tied to the symmetries of any state space. So
`hR`, `hcont`, `h0` and `hflip` together say no more than `2 ≤ n + 1`: in dimension two or
more a turn in the plane of the last two coordinates meets them, as
`Reversible.ball_can_flip_smoothly` does in three after rescaling time so the flip comes at
`t = 1`, and in dimension one nothing does. The
pure-state reachability content, that the symmetries of the bit supply such a path, is
`AffineBit.two_le_of_affine_bit` and `Turns.two_le_of_bitGroup`. -/
theorem bit_has_three_dimensions (𝒮 : Set (Pair n))
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (R : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : ∀ i j, Continuous fun t => R t i j)
    (h0 : R 0 = 1) (hflip : (R 1).mulVec (axis (n + 1)) = -axis (n + 1))
    {r : ℕ} (hr : n + 1 + 1 = 2 ^ r) : n + 1 = 3 ∧ r = 2 := by
  exact three_of_counting (interacting_bits_force_three_dimensions 𝒮 hP hL hSubspace)
    (two_le_of_smooth_flip (Nat.succ_pos n) R hR hcont h0 hflip) hr

/-- The same, with the counting of Step 3 spelled out. Let `K N` be the number of
probabilities that fix a state of `N` levels. Let `K` multiply when systems are joined and
grow with `N`, and let a bit need `n + 2` numbers, one more than the dimension of its ball.
Then the ball has three dimensions. -/
theorem bit_has_three_dimensions_of_count (𝒮 : Set (Pair n))
    (hP : ∀ ω ∈ 𝒮, ∀ a b : Coord n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (R : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : ∀ i j, Continuous fun t => R t i j)
    (h0 : R 0 = 1) (hflip : (R 1).mulVec (axis (n + 1)) = -axis (n + 1))
    (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (hK : K 2 = n + 1 + 1) : n + 1 = 3 := by
  obtain ⟨r, -, hr, -⟩ := Theory.Counting.bit_dimension K hmul hmono (n + 1) hK
  exact (bit_has_three_dimensions 𝒮 hP hL hSubspace R hR hcont h0 hflip hr).1

/-! ## Two dimensions across the pole: the exception

The algebraic heart needs three dimensions. With two it fails, and the failure is the
qubit. The tables `[[a, b], [b, -a]]` are closed under rotations of the plane on both
sides, and they fill only two of the four dimensions. -/

/-- The tables of the form `[[a, b], [b, -a]]`, as a linear map from the pair `(a, b)`. -/
def reflectionOf : ℝ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight !![(1 : ℝ), 0; 0, -1] +
    (LinearMap.snd ℝ ℝ ℝ).smulRight !![(0 : ℝ), 1; 1, 0]

theorem reflectionOf_apply (p : ℝ × ℝ) : reflectionOf p = !![p.1, p.2; p.2, -p.1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectionOf]

/-- The set of all tables `[[a, b], [b, -a]]`. -/
def reflections : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LinearMap.range reflectionOf

theorem mem_reflections {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ reflections ↔ M 0 0 + M 1 1 = 0 ∧ M 0 1 = M 1 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [reflectionOf_apply]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨(M 0 0, M 0 1), ?_⟩
    rw [reflectionOf_apply]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simpa using h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith

theorem eq_of_mem_reflections {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ reflections) :
    M = reflectionOf (M 0 0, M 0 1) := by
  obtain ⟨p, rfl⟩ := hM
  have h1 : reflectionOf p 0 0 = p.1 := by
    rw [reflectionOf_apply]
    simp
  have h2 : reflectionOf p 0 1 = p.2 := by
    rw [reflectionOf_apply]
    simp
  rw [h1, h2]

theorem reflectionOf_injective : Function.Injective reflectionOf := by
  intro p q h
  rw [reflectionOf_apply, reflectionOf_apply] at h
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  simp at h1 h2
  exact Prod.ext h1 h2

/-- A rotation of the plane has the form `[[c, -s], [s, c]]` with `c² + s² = 1`. -/
theorem rotation_two {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Q 1 1 = Q 0 0 ∧ Q 1 0 = -Q 0 1 ∧ Q 0 0 ^ 2 + Q 0 1 ^ 2 = 1 := by
  obtain ⟨horth, hdet⟩ := mem_rotations_iff.mp hQ
  have h00 := congrFun (congrFun horth 0) 0
  have h11 := congrFun (congrFun horth 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq] at h00 h11
  rw [Matrix.det_fin_two] at hdet
  have hsum : (Q 0 0 - Q 1 1) ^ 2 + (Q 0 1 + Q 1 0) ^ 2 = 0 := by
    linear_combination h00 + h11 - 2 * hdet
  have ha2 : (Q 0 0 - Q 1 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Q 0 0 - Q 1 1), sq_nonneg (Q 0 1 + Q 1 0)]
  have hb2 : (Q 0 1 + Q 1 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Q 0 0 - Q 1 1), sq_nonneg (Q 0 1 + Q 1 0)]
  have ha : Q 0 0 - Q 1 1 = 0 := by simpa using ha2
  have hb : Q 0 1 + Q 1 0 = 0 := by simpa using hb2
  refine ⟨by linarith, by linarith, by linarith⟩

theorem reflections_left {R T : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (hT : T ∈ reflections) :
    R * T ∈ reflections := by
  obtain ⟨r1, r2, -⟩ := rotation_two hR
  obtain ⟨t1, t2⟩ := mem_reflections.mp hT
  refine mem_reflections.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination R 0 0 * t1 + T 1 1 * r1 + T 0 1 * r2 - R 0 1 * t2
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination R 0 1 * t1 - T 0 0 * r2 - T 1 0 * r1 + R 0 0 * t2

theorem reflections_right {S T : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (hT : T ∈ reflections) :
    T * S ∈ reflections := by
  obtain ⟨s1, s2, -⟩ := rotation_two hS
  obtain ⟨t1, t2⟩ := mem_reflections.mp hT
  refine mem_reflections.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination S 0 0 * t1 + T 1 1 * s1 + T 0 1 * s2 - S 0 1 * t2
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination T 0 1 * s1 - T 1 1 * s2 + S 0 0 * t2 + S 0 1 * t1

/-- **In two dimensions the algebraic heart fails.** The tables `[[a, b], [b, -a]]` are
closed under rotations from the left and from the right. They are not only zero, and they
are not all tables: they have two dimensions out of four. This is the set of tables that
the shared bit of two qubits uses. -/
theorem reflections_invariant :
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ T ∈ reflections, R * T ∈ reflections) ∧
    (∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ T ∈ reflections, T * S ∈ reflections) ∧
    reflections ≠ ⊥ ∧ reflections ≠ ⊤ ∧ Module.finrank ℝ reflections = 2 := by
  refine ⟨fun R hR T hT => reflections_left hR hT, fun S hS T hT => reflections_right hS hT,
    ?_, ?_, ?_⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨reflectionOf (1, 0), ⟨_, rfl⟩, ?_⟩
    intro h
    have h0 := congrFun (congrFun h 0) 0
    rw [reflectionOf_apply] at h0
    simp at h0
  · intro h
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ reflections := h ▸ Submodule.mem_top
    have h2 := (mem_reflections.mp h1).1
    norm_num at h2
  · rw [reflections, LinearMap.finrank_range_of_inj reflectionOf_injective]
    simp

/-! ## The assumptions can be met

With `n = 2` the three assumptions hold together, so the theorem is not empty and its
bound cannot be improved. The example is the shared bit of two qubits. A state of two
qubits on the span of `00` and `11` is a point `(s, a, b)` of a unit ball. Its two bits
sit at height `s`, and its table across the pole is `[[a, b], [b, -a]]`. The last section
derives this dictionary from the qubit matrix of Step 4. -/

/-- An inequality between real numbers. It says that a point `(s, p, q)` of the unit ball
gives no negative probability to any pair of measurements. -/
theorem qubit_bound (s p q α a1 a2 β b1 b2 : ℝ) (h : s ^ 2 + p ^ 2 + q ^ 2 ≤ 1)
    (hu : α ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hv : β ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) :
    0 ≤ 1 + s * α + s * β + α * β + p * (a1 * b1 - a2 * b2) + q * (a1 * b2 + a2 * b1) := by
  have hs : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg p, sq_nonneg q]
  have hα : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
  have hβ : β ^ 2 ≤ 1 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
  obtain ⟨hs1, hs2⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one s).mp hs)
  obtain ⟨hα1, hα2⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one α).mp hα)
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one β).mp hβ)
  have hL0 : 0 ≤ 1 + s * α + s * β + α * β := by
    have e : 1 + s * α + s * β + α * β =
        (1 + s) / 2 * ((1 + α) * (1 + β)) + (1 - s) / 2 * ((1 - α) * (1 - β)) := by ring
    rw [e]
    have h1 : 0 ≤ (1 + α) * (1 + β) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ (1 + s) / 2) h1
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - s) / 2) h2
    linarith
  have hXY : (a1 * b1 - a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2 =
      (1 - α ^ 2) * (1 - β ^ 2) := by
    have e : (a1 * b1 - a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2 =
        (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
    have e1 : a1 ^ 2 + a2 ^ 2 = 1 - α ^ 2 := by linarith
    have e2 : b1 ^ 2 + b2 ^ 2 = 1 - β ^ 2 := by linarith
    rw [e, e1, e2]
  have hCS : (p * (a1 * b1 - a2 * b2) + q * (a1 * b2 + a2 * b1)) ^ 2 ≤
      (p ^ 2 + q ^ 2) * ((a1 * b1 - a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2) := by
    nlinarith [sq_nonneg (p * (a1 * b2 + a2 * b1) - q * (a1 * b1 - a2 * b2))]
  have h3 : (p ^ 2 + q ^ 2) * ((a1 * b1 - a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2) ≤
      (1 - s ^ 2) * ((1 - α ^ 2) * (1 - β ^ 2)) := by
    rw [hXY]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h4 : (1 - s ^ 2) * ((1 - α ^ 2) * (1 - β ^ 2)) ≤ (1 + s * α + s * β + α * β) ^ 2 := by
    nlinarith [sq_nonneg (α + β + s * (1 + α * β))]
  have h5 := abs_le_of_sq_le_sq' (hCS.trans (h3.trans h4)) hL0
  linarith [h5.1]

theorem dotProduct_self_two (u : Coord 2 → ℝ) :
    u ⬝ᵥ u = u (Sum.inl ()) ^ 2 + u (Sum.inr 0) ^ 2 + u (Sum.inr 1) ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

theorem weight_shape_two (s p q : ℝ) (u v : Coord 2 → ℝ) :
    weight (shape s (reflectionOf (p, q))) u v =
      1 + s * u (Sum.inl ()) + s * v (Sum.inl ()) + u (Sum.inl ()) * v (Sum.inl ()) +
        p * (u (Sum.inr 0) * v (Sum.inr 0) - u (Sum.inr 1) * v (Sum.inr 1)) +
        q * (u (Sum.inr 0) * v (Sum.inr 1) + u (Sum.inr 1) * v (Sum.inr 0)) := by
  rw [reflectionOf_apply]
  simp [weight, shape, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, pole]
  ring

/-- The shared bit of two qubits, as a set of triples. -/
def qubitShared : Set (Pair 2) :=
  {ω | ∃ (s : ℝ) (p : ℝ × ℝ), s ^ 2 + p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ ω = shape s (reflectionOf p)}

theorem qubitShared_weight_nonneg : ∀ ω ∈ qubitShared, ∀ a b : Coord 2 → ℝ,
    a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b := by
  rintro ω ⟨s, ⟨p, q⟩, hs, rfl⟩ u v hu hv
  rw [weight_shape_two]
  rw [dotProduct_self_two] at hu hv
  exact qubit_bound s p q _ _ _ _ _ _ hs hu hv

theorem size_left {R T : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (hT : T ∈ reflections) :
    (R * T) 0 0 ^ 2 + (R * T) 0 1 ^ 2 = T 0 0 ^ 2 + T 0 1 ^ 2 := by
  obtain ⟨-, -, r3⟩ := rotation_two hR
  obtain ⟨t1, t2⟩ := mem_reflections.mp hT
  have t1' : T 1 1 = -T 0 0 := by linarith
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← t2, t1']
  linear_combination (T 0 0 ^ 2 + T 0 1 ^ 2) * r3

theorem size_right {S : Matrix (Fin 2) (Fin 2) ℝ} (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (T * S) 0 0 ^ 2 + (T * S) 0 1 ^ 2 = T 0 0 ^ 2 + T 0 1 ^ 2 := by
  obtain ⟨s1, s2, s3⟩ := rotation_two hS
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [s1, s2]
  linear_combination (T 0 0 ^ 2 + T 0 1 ^ 2) * s3

theorem qubitShared_turn : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
    ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitShared,
      turn R S ω ∈ qubitShared := by
  rintro R hR S hS ω ⟨s, p, hs, rfl⟩
  rw [turn_shape]
  have hM : reflectionOf p ∈ reflections := ⟨p, rfl⟩
  have h1 := reflections_left hR hM
  have h2 := reflections_right (transpose_mem_rotations hS) h1
  have e1 := size_left hR hM
  have e2 := size_right (R * reflectionOf p) (transpose_mem_rotations hS)
  have e0 : reflectionOf p 0 0 ^ 2 + reflectionOf p 0 1 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [reflectionOf_apply]
    simp
  refine ⟨s, ((R * reflectionOf p * Sᵀ) 0 0, (R * reflectionOf p * Sᵀ) 0 1), ?_, ?_⟩
  · show s ^ 2 + (R * reflectionOf p * Sᵀ) 0 0 ^ 2 + (R * reflectionOf p * Sᵀ) 0 1 ^ 2 ≤ 1
    linarith
  · rw [← eq_of_mem_reflections h2]

theorem sharedBit_qubitShared : sharedBit qubitShared = qubitShared := by
  ext ω
  constructor
  · exact fun h => h.1
  · rintro ⟨s, p, hs, rfl⟩
    exact ⟨⟨s, p, hs, rfl⟩, weight_shape s _⟩

theorem layout_injective : Function.Injective (layout (n := n)) := by
  rintro ⟨σ, M⟩ ⟨τ, N⟩ h
  have h1 : σ = τ := by rw [← height_layout σ M, ← height_layout τ N, h]
  have h2 : M = N := by
    rw [layout_apply, layout_apply] at h
    exact (Matrix.fromBlocks_inj.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2).2.2.2
  rw [h1, h2]

/-- The differences of states of the shared bit of two qubits, as a linear picture of
three numbers: a change of height and a change of `(a, b)`. -/
def qubitLayout : ℝ × (ℝ × ℝ) →ₗ[ℝ] Pair 2 :=
  layout ∘ₗ (LinearMap.id.prodMap reflectionOf)

theorem qubitLayout_apply (σ : ℝ) (p : ℝ × ℝ) :
    qubitLayout (σ, p) = layout (σ, reflectionOf p) :=
  rfl

theorem qubitLayout_injective : Function.Injective qubitLayout := by
  rintro ⟨σ, p⟩ ⟨τ, q⟩ h
  rw [qubitLayout_apply, qubitLayout_apply] at h
  have h' := layout_injective h
  rw [Prod.mk.injEq] at h'
  rw [h'.1, reflectionOf_injective h'.2]

theorem vectorSpan_qubitShared : vectorSpan ℝ qubitShared = LinearMap.range qubitLayout := by
  apply le_antisymm
  · rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨ω₁, ⟨s₁, p₁, -, rfl⟩, ω₂, ⟨s₂, p₂, -, rfl⟩, rfl⟩
    refine LinearMap.mem_range.mpr ⟨(s₁ - s₂, p₁ - p₂), ?_⟩
    rw [qubitLayout_apply, map_sub]
    exact (shape_sub_shape _ _ _ _).symm
  · rintro _ ⟨⟨σ, a, b⟩, rfl⟩
    have hsub : ∀ (s s' : ℝ) (p p' : ℝ × ℝ), s ^ 2 + p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
        s' ^ 2 + p'.1 ^ 2 + p'.2 ^ 2 ≤ 1 →
        qubitLayout ((s, p) - (s', p')) ∈ vectorSpan ℝ qubitShared := by
      intro s s' p p' h h'
      have hv := vsub_mem_vectorSpan ℝ
        (show shape s (reflectionOf p) ∈ qubitShared from ⟨s, p, h, rfl⟩)
        (show shape s' (reflectionOf p') ∈ qubitShared from ⟨s', p', h', rfl⟩)
      rw [vsub_eq_sub, shape_sub_shape, ← map_sub] at hv
      rw [Prod.mk_sub_mk, qubitLayout_apply]
      exact hv
    have z : (0 : ℝ) ^ 2 + ((0 : ℝ), (0 : ℝ)).1 ^ 2 + ((0 : ℝ), (0 : ℝ)).2 ^ 2 ≤ 1 := by
      norm_num
    have k1 := hsub 1 0 (0, 0) (0, 0) (by norm_num) z
    have k2 := hsub 0 0 (1, 0) (0, 0) (by norm_num) z
    have k3 := hsub 0 0 (0, 1) (0, 0) (by norm_num) z
    have e : ((σ, a, b) : ℝ × ℝ × ℝ) =
        σ • (((1 : ℝ), ((0 : ℝ), (0 : ℝ))) - (0, (0, 0))) +
          a • (((0 : ℝ), ((1 : ℝ), (0 : ℝ))) - (0, (0, 0))) +
          b • (((0 : ℝ), ((0 : ℝ), (1 : ℝ))) - (0, (0, 0))) := by
      simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ σ k1)
      (Submodule.smul_mem _ a k2)) (Submodule.smul_mem _ b k3)

theorem finrank_qubitShared :
    Module.finrank ℝ (vectorSpan ℝ (sharedBit qubitShared)) = 2 + 1 := by
  rw [sharedBit_qubitShared, vectorSpan_qubitShared,
    LinearMap.finrank_range_of_inj qubitLayout_injective]
  simp

/-- **The assumptions can be met, and three is reached.** The shared bit of two qubits
meets all three assumptions of `interacting_bits_force_three_dimensions` with `n = 2`,
that is, with a ball of three dimensions. So the assumptions do not contradict each other,
and the bound `n + 1 ≤ 3` is the best possible. -/
theorem qubitShared_satisfies_hypotheses :
    (∀ ω ∈ qubitShared, ∀ a b : Coord 2 → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → 0 ≤ weight ω a b) ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitShared,
        turn R S ω ∈ qubitShared) ∧
    Module.finrank ℝ (vectorSpan ℝ (sharedBit qubitShared)) = 2 + 1 :=
  ⟨qubitShared_weight_nonneg, qubitShared_turn, finrank_qubitShared⟩

/-! ## The witness is the usual two-qubit family

A state of two qubits that reads only `00` or `11` is one qubit matrix, placed on that
span. The two bits sit at one height on the pole, and the table across the pole is
`[[a, b], [b, -a]]`. Those are the coordinates of `qubitShared`. -/

open scoped Kronecker ComplexOrder

noncomputable section

/-- A matrix of one bit, placed on the span of `00` and `11`. The outcomes `01` and `10`
stay empty. -/
def onMatching (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then M p.1 q.1 else 0

/-- The qubit matrix of Step 4, placed on the span of `00` and `11`. -/
def matchingState (a b s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  onMatching (Qubit.ρ a b s)

/-- The three Pauli matrices. The pole is `σz`. Across the pole, `0` is `σx` and `1` is
`σy`. -/
def pauli : Coord 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim (fun _ => Qubit.σz) fun i => if i = 0 then Qubit.σx else Qubit.σy

theorem pauli_pole : pauli (Sum.inl ()) = Qubit.σz := rfl

theorem pauli_zero : pauli (Sum.inr 0) = Qubit.σx := by
  simp [pauli]

theorem pauli_one : pauli (Sum.inr 1) = Qubit.σy := by
  simp [pauli, show (1 : Fin 2) ≠ 0 by decide]

/-- `fin_cases` writes `0` as `Fin.mk`, which is not the numeral `0`. -/
theorem pauli_mk_zero (h : 0 < 2) : pauli (Sum.inr ⟨0, h⟩) = Qubit.σx := by
  have hk : (⟨0, h⟩ : Fin 2) = 0 := Fin.ext (by simp)
  simp [pauli, hk]

/-- `fin_cases` writes `1` as `Fin.mk`, which is not the numeral `1`. -/
theorem pauli_mk_one (h : 1 < 2) : pauli (Sum.inr ⟨1, h⟩) = Qubit.σy := by
  simp [pauli]

private lemma fin_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

private lemma fin_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- The average of `A` on the first bit and `B` on the second. -/
def expect (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (ρ * (A ⊗ₖ B)).trace

/-- The state of the first bit, read from the three Pauli averages. -/
def blochLeft (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Coord 2 → ℝ :=
  fun i => (expect ρ (pauli i) 1).re

/-- The state of the second bit, read from the three Pauli averages. -/
def blochRight (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Coord 2 → ℝ :=
  fun j => (expect ρ 1 (pauli j)).re

/-- The table of correlations, one entry for each pair of Pauli matrices. -/
def blochCorr (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Coord 2) (Coord 2) ℝ :=
  fun i j => (expect ρ (pauli i) (pauli j)).re

/-- The ball coordinates of a two-qubit state: two Bloch vectors and their correlations. -/
def blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Pair 2 :=
  (blochLeft ρ, blochRight ρ, blochCorr ρ)

theorem trace_onMatching (M A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((onMatching M) * (A ⊗ₖ B)).trace =
      M 0 0 * (A 0 0 * B 0 0) + M 0 1 * (A 1 0 * B 1 0) +
        M 1 0 * (A 0 1 * B 0 1) + M 1 1 * (A 1 1 * B 1 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, onMatching, Matrix.kronecker_apply, fin_zero_ne_one, fin_one_ne_zero,
    eq_self, and_true, and_false, ite_true, ite_false]
  ring

private lemma expect_corners (a b s : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    expect (matchingState a b s) A B =
      Qubit.ρ a b s 0 0 * (A 0 0 * B 0 0) +
        Qubit.ρ a b s 0 1 * (A 1 0 * B 1 0) +
        Qubit.ρ a b s 1 0 * (A 0 1 * B 0 1) +
        Qubit.ρ a b s 1 1 * (A 1 1 * B 1 1) := by
  simpa [expect, matchingState] using trace_onMatching (Qubit.ρ a b s) A B

private lemma expect_zI (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σz (1 : Matrix (Fin 2) (Fin 2) ℂ) = (s : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σz]
  ring

private lemma expect_xI (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σx (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σx]

private lemma expect_yI (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σy (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σy]

private lemma expect_Iz (a b s : ℝ) :
    expect (matchingState a b s) (1 : Matrix (Fin 2) (Fin 2) ℂ) Qubit.σz = (s : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σz]
  ring

private lemma expect_Ix (a b s : ℝ) :
    expect (matchingState a b s) (1 : Matrix (Fin 2) (Fin 2) ℂ) Qubit.σx = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σx]

private lemma expect_Iy (a b s : ℝ) :
    expect (matchingState a b s) (1 : Matrix (Fin 2) (Fin 2) ℂ) Qubit.σy = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σy]

private lemma expect_zz (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σz Qubit.σz = 1 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σz]
  ring

private lemma expect_zx (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σz Qubit.σx = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σz, Qubit.σx]

private lemma expect_zy (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σz Qubit.σy = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σz, Qubit.σy]

private lemma expect_xz (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σx Qubit.σz = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σx, Qubit.σz]

private lemma expect_yz (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σy Qubit.σz = 0 := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σy, Qubit.σz]

private lemma expect_xx (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σx Qubit.σx = (a : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σx]
  ring

private lemma two_I_cancel (a b : ℝ) :
    (↑a - ↑b * Complex.I) / 2 * Complex.I +
        -((↑a + ↑b * Complex.I) / 2 * Complex.I) = (b : ℂ) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (↑a - ↑b * Complex.I) / 2 * Complex.I +
        -((↑a + ↑b * Complex.I) / 2 * Complex.I)
      = ((↑a - ↑b * Complex.I) - (↑a + ↑b * Complex.I)) * Complex.I / 2 := by ring
    _ = (-(2 * ↑b * Complex.I)) * Complex.I / 2 := by ring
    _ = -(↑b * (Complex.I * Complex.I)) := by ring
    _ = (b : ℂ) := by rw [hI]; ring

private lemma expect_xy (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σx Qubit.σy = (b : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σx, Qubit.σy]
  exact two_I_cancel a b

private lemma expect_yx (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σy Qubit.σx = (b : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σy, Qubit.σx]
  exact two_I_cancel a b

private lemma expect_yy (a b s : ℝ) :
    expect (matchingState a b s) Qubit.σy Qubit.σy = (-a : ℂ) := by
  rw [expect_corners, Qubit.ρ_eq]
  simp [Qubit.σy]
  ring

theorem onMatching_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (onMatching M)ᴴ = onMatching (Mᴴ) := by
  ext p q
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [Matrix.conjTranspose_apply, onMatching, hp, hq]

theorem onMatching_isHermitian {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (onMatching M).IsHermitian := by
  rw [Matrix.IsHermitian, onMatching_conjTranspose, hM]

theorem onMatching_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (onMatching M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    onMatching, fin_zero_ne_one, fin_one_ne_zero, eq_self, and_true, and_false, ite_true,
    ite_false]
  ring

theorem onMatching_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 × Fin 2 → ℂ)
    (p : Fin 2 × Fin 2) :
    (onMatching M *ᵥ v) p =
      if p.1 = p.2 then (M *ᵥ fun i => v (i, i)) p.1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, onMatching]
  by_cases hp : p.1 = p.2
  · simp only [hp, fin_zero_ne_one, fin_one_ne_zero, eq_self, and_true, and_false, ite_true,
      ite_false, zero_mul, add_zero, zero_add]
  · simp only [hp, fin_zero_ne_one, fin_one_ne_zero, false_and, and_false, ite_false, zero_mul,
      add_zero]

theorem onMatching_quad (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    star v ⬝ᵥ (onMatching M *ᵥ v) =
      star (fun i : Fin 2 => v (i, i)) ⬝ᵥ (M *ᵥ fun i => v (i, i)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, onMatching_mulVec,
    fin_zero_ne_one, fin_one_ne_zero, eq_self, ite_true, ite_false, Pi.star_apply]
  ring

/-- Placing a matrix on the span of `00` and `11` keeps positive semidefiniteness, and
nothing else. -/
theorem onMatching_posSemidef_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (onMatching M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    have hM : M = (onMatching M).submatrix (fun i : Fin 2 => (i, i)) (fun i => (i, i)) := by
      ext i j
      simp [Matrix.submatrix_apply, onMatching]
    rw [hM]
    exact h.submatrix _
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (onMatching_isHermitian h.isHermitian) fun v => ?_
    rw [onMatching_quad]
    exact h.dotProduct_mulVec_nonneg _

/-- **The embedded matrix is Hermitian.** It is the first condition on a density matrix. -/
theorem matchingState_isHermitian (a b s : ℝ) : (matchingState a b s).IsHermitian :=
  onMatching_isHermitian (Qubit.ρ_isHermitian a b s)

/-- **The embedded matrix has trace one.** The chances of the four outcomes add to one. -/
theorem matchingState_trace (a b s : ℝ) : (matchingState a b s).trace = 1 := by
  unfold matchingState
  rw [onMatching_trace, Qubit.ρ_trace]

/-- **The embedded matrix is a state exactly on the unit ball.** This is Step 4, read on
the span of `00` and `11`. -/
theorem matchingState_posSemidef_iff (a b s : ℝ) :
    (matchingState a b s).PosSemidef ↔ s ^ 2 + a ^ 2 + b ^ 2 ≤ 1 := by
  rw [matchingState, onMatching_posSemidef_iff, Qubit.ρ_posSemidef_iff]
  constructor <;> intro h <;> linarith

theorem blochLeft_matching (a b s : ℝ) :
    blochLeft (matchingState a b s) = s • pole 2 := by
  funext i
  cases i with
  | inl u =>
    cases u
    rw [blochLeft, pauli_pole, expect_zI]
    simp [Pi.smul_apply, pole, Sum.elim_inl, smul_eq_mul]
  | inr k =>
    fin_cases k
    · rw [blochLeft, pauli_mk_zero, expect_xI]
      simp [Pi.smul_apply, pole, Sum.elim_inr, smul_eq_mul, mul_zero]
    · rw [blochLeft, pauli_mk_one, expect_yI]
      simp [Pi.smul_apply, pole, Sum.elim_inr, smul_eq_mul, mul_zero]

theorem blochRight_matching (a b s : ℝ) :
    blochRight (matchingState a b s) = s • pole 2 := by
  funext j
  cases j with
  | inl u =>
    cases u
    rw [blochRight, pauli_pole, expect_Iz]
    simp [Pi.smul_apply, pole, Sum.elim_inl, smul_eq_mul]
  | inr k =>
    fin_cases k
    · rw [blochRight, pauli_mk_zero, expect_Ix]
      simp [Pi.smul_apply, pole, Sum.elim_inr, smul_eq_mul, mul_zero]
    · rw [blochRight, pauli_mk_one, expect_Iy]
      simp [Pi.smul_apply, pole, Sum.elim_inr, smul_eq_mul, mul_zero]

theorem blochCorr_matching (a b s : ℝ) :
    blochCorr (matchingState a b s) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (reflectionOf (a, b)) := by
  ext i j
  cases i with
  | inl u =>
    cases u
    cases j with
    | inl v =>
      cases v
      rw [blochCorr, pauli_pole, expect_zz]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, Complex.one_re]
    | inr l =>
      fin_cases l
      · rw [blochCorr, pauli_pole, pauli_mk_zero, expect_zx]
        simp [Matrix.fromBlocks_apply₁₂, Complex.zero_re]
      · rw [blochCorr, pauli_pole, pauli_mk_one, expect_zy]
        simp [Matrix.fromBlocks_apply₁₂, Complex.zero_re]
  | inr k =>
    cases j with
    | inl v =>
      cases v
      fin_cases k
      · rw [blochCorr, pauli_mk_zero, pauli_pole, expect_xz]
        simp [Matrix.fromBlocks_apply₂₁, Complex.zero_re]
      · rw [blochCorr, pauli_mk_one, pauli_pole, expect_yz]
        simp [Matrix.fromBlocks_apply₂₁, Complex.zero_re]
    | inr l =>
      fin_cases k <;> fin_cases l
      · rw [blochCorr, pauli_mk_zero, expect_xx]
        simp [Matrix.fromBlocks_apply₂₂, reflectionOf_apply, Complex.ofReal_re]
      · rw [blochCorr, pauli_mk_zero, pauli_mk_one, expect_xy]
        simp [Matrix.fromBlocks_apply₂₂, reflectionOf_apply, Complex.ofReal_re]
      · rw [blochCorr, pauli_mk_one, pauli_mk_zero, expect_yx]
        simp [Matrix.fromBlocks_apply₂₂, reflectionOf_apply, Complex.ofReal_re]
      · rw [blochCorr, pauli_mk_one, expect_yy]
        simp [Matrix.fromBlocks_apply₂₂, reflectionOf_apply, Complex.ofReal_re]

/-- **The dictionary.** The ball coordinates of the embedded qubit are height `s` on both
bits and the table `[[a, b], [b, -a]]` across the pole. -/
theorem bloch_matching (a b s : ℝ) :
    blochPair (matchingState a b s) = shape s (reflectionOf (a, b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact blochLeft_matching a b s
  · exact blochRight_matching a b s
  · exact blochCorr_matching a b s

/-- **The witness is the usual family of two-qubit states.** A triple lies in `qubitShared`
exactly when it is the ball data of the qubit matrix of Step 4 placed on the span of `00`
and `11`, for a point of the unit ball. -/
theorem mem_qubitShared_iff (ω : Pair 2) :
    ω ∈ qubitShared ↔ ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 ≤ 1 ∧
      ω = blochPair (matchingState a b s) := by
  constructor
  · rintro ⟨s, p, hball, rfl⟩
    exact ⟨p.1, p.2, s, hball, (bloch_matching p.1 p.2 s).symm⟩
  · rintro ⟨a, b, s, hball, rfl⟩
    exact ⟨s, (a, b), hball, bloch_matching a b s⟩

end

end Theory.ThreeDimensions
