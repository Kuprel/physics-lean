import FromAxioms.Turns

/-!
# An axial symmetry generates all rotations under transitivity

In odd ambient dimension an axial symmetry is minus a hyperplane reflection.
Transitivity supplies every axis. Cartan and Dieudonné give generation up to
sign, and the determinant selects the correct sign.
-/

namespace FromAxioms.SphereGroups
open Matrix ThreeDimensions Turns Set
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Coord n) (Coord n) ℝ
local notation "V" => Coord n → ℝ
local notation "E" => EuclideanSpace ℝ (Coord n)

/-- Keep the axis and reverse every perpendicular direction. -/
def axial (u : V) : M := (2 : ℝ) • vecMulVec u u - 1

variable {𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)}

theorem axial_orbit (h : TransitiveRotations 𝒢)
    {u : V} (hu : u ⬝ᵥ u = 1) (ha : axial u ∈ 𝒢)
    {v : V} (hv : v ⬝ᵥ v = 1) : axial v ∈ 𝒢 := by
  obtain ⟨A, hA, rfl⟩ := h.transitive _ _ hu hv
  have he : A * Aᵀ = 1 := (mem_rotations_iff'.mp (h.rotations hA)).1
  have hm := h.mul_mem _ (h.mul_mem _ hA _ ha) _ (h.transpose_mem _ hA)
  rwa [axial, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, he] at hm

theorem axial_apply (u : E) (hu : ‖u‖ = 1) (v : E) :
    ((ℝ ∙ u).reflection v).ofLp = axial u.ofLp *ᵥ v.ofLp := by
  rw [Submodule.reflection_singleton_apply, EuclideanSpace.inner_eq_star_dotProduct, axial,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  simp [hu, dotProduct_comm v.ofLp, two_smul]

theorem rotations_up_to_sign (h : TransitiveRotations 𝒢)
    {u : V} (hu : u ⬝ᵥ u = 1) (ha : axial u ∈ 𝒢) (R : E ≃ₗᵢ[ℝ] E) :
    ∃ A : M, (A ∈ 𝒢 ∨ -A ∈ 𝒢) ∧ ∀ v, (R v).ofLp = A *ᵥ v.ofLp := by
  obtain ⟨l, -, rfl⟩ := R.reflections_generate_dim
  induction l with
  | nil => exact ⟨1, Or.inl h.one_mem, fun v => by simp⟩
  | cons x l ih =>
    obtain ⟨A,hA,he⟩ := ih
    by_cases hx : x = 0
    · subst x
      exact ⟨A,hA,fun v => by
        have ht (x : E) : (⊤ : Submodule ℝ E).reflection x = x :=
          Submodule.reflection_mem_subspace_eq_self Submodule.mem_top
        simpa [ht] using he v⟩
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hs : ℝ ∙ y = ℝ ∙ x :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (norm_ne_zero_iff.mpr hx))) _
    have hm : axial y.ofLp ∈ 𝒢 := by
      apply axial_orbit h hu ha
      have e := real_inner_self_eq_norm_sq y
      rw [EuclideanSpace.inner_eq_star_dotProduct, hy] at e
      simpa using e
    refine ⟨-(axial y.ofLp * A), ?_, fun v => ?_⟩
    · rcases hA with hA | hA
      · exact Or.inr (by rw [neg_neg]; exact h.mul_mem _ hm _ hA)
      · exact Or.inl (by rw [← Matrix.mul_neg]; exact h.mul_mem _ hm _ hA)
    · rw [List.map_cons, List.prod_cons]
      change ((ℝ ∙ x)ᗮ.reflection ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod v)).ofLp = _
      simp only [← hs,
        Submodule.reflection_orthogonal_apply, WithLp.ofLp_neg, axial_apply y hy, he,
        Matrix.mulVec_mulVec, Matrix.neg_mulVec]


/-- One axial symmetry forces the full group in every odd dimension. -/
theorem full_of_axial (hn : Even n) (h : TransitiveRotations 𝒢)
    {u : V} (hu : u ⬝ᵥ u = 1) (ha : axial u ∈ 𝒢) :
    𝒢 = Matrix.specialOrthogonalGroup (Coord n) ℝ := by
  refine Subset.antisymm h.rotations fun R hR => ?_
  have hi (v w : E) : ⟪R.toEuclideanLin v, R.toEuclideanLin w⟫ = ⟪v,w⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact orthogonal_dotProduct (rotation_transpose_mul hR) _ _
  let f := (R.toEuclideanLin.isometryOfInner hi).toLinearIsometryEquiv rfl
  obtain ⟨A,hA,he⟩ := rotations_up_to_sign h hu ha f
  have hh : R = A := Matrix.mulVec_injective (funext fun v => he (WithLp.toLp 2 v))
  subst A
  rcases hA with hA | hA
  · exact hA
  · have hm := (mem_rotations_iff'.mp (h.rotations hA)).2
    have ho : Odd (Fintype.card (Coord n)) := by
      simp only [Coord, Fintype.card_sum, Fintype.card_punit, Fintype.card_fin]
      exact odd_one.add_even hn
    rw [Matrix.det_neg, ho.neg_one_pow, (mem_rotations_iff'.mp hR).2] at hm
    norm_num at hm


theorem pole_axial : axial (pole n) = aboutPole (-1) := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
    norm_num [axial, aboutPole, pole, Matrix.one_apply, vecMulVec_apply,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem full_iff (hn : Even n) (h : TransitiveRotations 𝒢) :
    𝒢 = Matrix.specialOrthogonalGroup (Coord n) ℝ ↔ aboutPole (-1) ∈ 𝒢 := by
  constructor
  · intro e
    rw [e]
    apply aboutPole_mem_rotations
    rw [mem_rotations_iff]
    simp [Matrix.det_neg, hn.neg_one_pow]
  · rw [← pole_axial]
    exact full_of_axial hn h pole_dotProduct_pole

end
end FromAxioms.SphereGroups
