import FromAxioms.Turns

/-!
# Transitive rotation groups in three dimensions

A rotation exchanging antipodes is a half-turn. Transitivity moves its
axis anywhere on the sphere. Two such half-turns give any rotation about
the pole. This proves the three-dimensional case without a classification.
-/

namespace FromAxioms.SphereThree

open Matrix Set ThreeDimensions Turns
noncomputable section

local notation "M" => Matrix (Coord 2) (Coord 2) ℝ
local notation "X" => Coord 2 → ℝ

/-- Half-turn about a unit vector. -/
def spin (v : X) : M := (2 : ℝ) • vecMulVec v v - 1

def axis (t : ℝ) : X := Sum.elim (fun _ => 0) ![-Real.sin t, Real.cos t]

theorem unit_axis (t : ℝ) : axis t ⬝ᵥ axis t = 1 := by
  simpa [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, axis, sq] using
    Real.sin_sq_add_cos_sq t

theorem spin_zero : spin (axis 0) = tilt Real.pi := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [spin, axis, tilt, tiltThree, coordThree, vecMulVec, Matrix.one_apply,
      Sum.inl_ne_inr, Sum.inr_ne_inl] <;> rfl

theorem spin_mul (t : ℝ) :
    spin (axis t) * spin (axis 0) = aboutPole (planeTurn (2 * t)) := by
  have hs := Real.sin_sq_add_cos_sq t
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [spin, axis, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      vecMulVec, Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl, aboutPole, planeTurn,
      Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith

theorem spin_conj {A : M} (hA : A ∈ rotationsThree) (v : X) :
    A * spin v * Aᵀ = spin (A *ᵥ v) := by
  simp [spin, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, (mem_rotations_iff'.mp hA).1]

theorem spin_invol : spin (axis 0) * spin (axis 0) = 1 := by
  have ht : (spin (axis 0))ᵀ = spin (axis 0) := by
    simp [spin, Matrix.transpose_vecMulVec]
  have h := (mem_rotations_iff'.mp (show spin (axis 0) ∈ rotationsThree by
    rw [spin_zero]; exact tilt_mem _)).1
  rwa [ht] at h

/-- A group moving a point to its antipode contains a half-turn. -/
theorem exists_spin {𝒢 : Set M} (h : TransitiveRotations 𝒢) : ∃ t, spin (axis t) ∈ 𝒢 := by
  obtain ⟨A, hA, hp⟩ := h.transitive (pole 2) (-pole 2) pole_dotProduct_pole
    (by rw [neg_dotProduct_neg, pole_dotProduct_pole])
  have hf : spin (axis 0) *ᵥ pole 2 = -pole 2 := by
    ext i
    rw [mulVec_pole]
    rcases i with ⟨⟩ | i <;>
      simp [spin, axis, vecMulVec, pole, Sum.inr_ne_inl]
  have ht := rotationsThree_mul A (h.rotations hA) (spin (axis 0))
    (by rw [spin_zero]; exact tilt_mem _)
  obtain ⟨R, hR, he⟩ := eq_aboutPole_of_mulVec_pole ht (by
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_neg, hp, neg_neg])
  obtain ⟨φ, rfl⟩ := eq_planeTurn hR
  have hφ := spin_mul (φ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← he] at hφ
  have heq := congrArg (fun B : M => B * spin (axis 0)) hφ
  simp only [Matrix.mul_assoc, spin_invol, Matrix.mul_one] at heq
  exact ⟨φ / 2, heq.symm ▸ hA⟩

/-- Conjugate that half-turn to each equatorial axis. Products of two
such half-turns give every rotation about the pole. -/
theorem all_pole_turns {𝒢 : Set M} (h : TransitiveRotations 𝒢)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    aboutPole R ∈ 𝒢 := by
  obtain ⟨t, ht⟩ := exists_spin h
  have mem (s) : spin (axis s) ∈ 𝒢 := by
    obtain ⟨A, hA, he⟩ := h.transitive _ _ (unit_axis t) (unit_axis s)
    have hm := h.mul_mem _ (h.mul_mem A hA _ ht) _ (h.transpose_mem A hA)
    rwa [spin_conj (h.rotations hA), he] at hm
  obtain ⟨φ, rfl⟩ := eq_planeTurn hR
  have hφ := spin_mul (φ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hφ
  rw [← hφ]
  exact h.mul_mem _ (mem _) _ (mem _)

/-- A rotation first moves the pole and then differs by a turn fixing that pole. -/
theorem rotations_of_transitive {𝒢 : Set (Matrix (Coord 2) (Coord 2) ℝ)}
    (hcore : TransitiveRotations 𝒢) : rotationsThree ⊆ 𝒢 := by
  intro A hA
  have hu : (A *ᵥ pole 2) ⬝ᵥ (A *ᵥ pole 2) = 1 := by
    rw [orthogonal_dotProduct (rotation_transpose_mul hA), pole_dotProduct_pole]
  obtain ⟨B, hB, hBu⟩ := hcore.transitive _ _ pole_dotProduct_pole hu
  have hrot := hcore.rotations hB
  have hC := rotationsThree_mul _ (transpose_mem_rotations' hrot) _ hA
  have hCp : (Bᵀ * A) *ᵥ pole 2 = pole 2 := by
    rw [← Matrix.mulVec_mulVec, ← hBu, Matrix.mulVec_mulVec, rotation_transpose_mul hrot,
      Matrix.one_mulVec]
  obtain ⟨R, hR, he⟩ := eq_aboutPole_of_mulVec_pole hC hCp
  have hm := hcore.mul_mem _ hB _ (all_pole_turns hcore hR)
  rw [← he, ← Matrix.mul_assoc, (mem_rotations_iff'.mp hrot).1, Matrix.one_mul] at hm
  exact hm

theorem rotationsThree_subset {𝒢 : Set M} (hG : BitGroup 𝒢) : rotationsThree ⊆ 𝒢 :=
  (rotations_of_transitive hG.core.1).trans hG.core.2

/-- Every transitive rotation group in dimension three is the whole rotation group. -/
theorem transitive_iff {𝒢 : Set M} : TransitiveRotations 𝒢 ↔ 𝒢 = rotationsThree := by
  constructor
  · exact fun h => Subset.antisymm h.rotations (rotations_of_transitive h)
  · rintro rfl
    exact rotations_transitiveRotations

end
end FromAxioms.SphereThree
