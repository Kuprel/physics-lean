import FromAxioms.SphereGroups
import FromAxioms.Exceptional

/-!
# Reducing the higher sphere classification to groups without an axial symmetry
-/

namespace FromAxioms.SphereCases
open Matrix ThreeDimensions Turns G2Form Set
noncomputable section

local notation "M" => Matrix (Coord 6) (Coord 6) ℝ

/-- The case without an axial symmetry, proved in `SphereRecovery.nonaxial_cases`. -/
def NonaxialCases : Prop :=
  (∀ n, Even n → 4 ≤ n → ∀ 𝒢 : Set (Matrix (Coord n) (Coord n) ℝ),
    TransitiveRotations 𝒢 → aboutPole (-1) ∉ 𝒢 → n = 6) ∧
  ∀ 𝒢 : Set M, TransitiveRotations 𝒢 → aboutPole (-1) ∉ 𝒢 →
    ∃ O : M, Oᵀ * O = 1 ∧ (∀ g ∈ 𝒢, Oᵀ * g * O ∈ stabilizer) ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, O * extend U * Oᵀ ∈ 𝒢

theorem classification_iff : HigherSphereClassification ↔ NonaxialCases := by
  constructor
  · rintro ⟨h,h7⟩
    constructor
    · intro n hn h4 𝒢 hg hm
      exact by_contra fun h6 => hm ((SphereGroups.full_iff hn hg).mp (h n hn h4 h6 𝒢 hg))
    · intro 𝒢 hg hm
      rcases h7 𝒢 hg with he | ⟨O,hO,he⟩
      · exact (hm ((SphereGroups.full_iff (by decide) hg).mp he)).elim
      refine ⟨O,hO,?_,fun U hU => he.symm.subset ⟨_, extend_mem hU, rfl⟩⟩
      rw [he]
      rintro _ ⟨A,hA,rfl⟩
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hO, Matrix.one_mul, Matrix.mul_assoc,
        hO, Matrix.mul_one]
  · rintro ⟨h,h7⟩
    constructor
    · intro n hn h4 hne 𝒢 hg
      apply (SphereGroups.full_iff hn hg).mpr
      exact by_contra fun hm => hne (h n hn h4 𝒢 hg hm)
    · intro 𝒢 hg
      by_cases hm : aboutPole (-1) ∈ 𝒢
      · exact Or.inl ((SphereGroups.full_iff (by decide) hg).mpr hm)
      obtain ⟨O,hO,hp,hu⟩ := h7 𝒢 hg hm
      exact Or.inr ⟨O,hO,Exceptional.full_stabilizer hg hO hp hu⟩

theorem exceptional_nonaxial : TransitiveRotations stabilizer ∧
    aboutPole (-1) ∉ stabilizer := by
  obtain ⟨h,hne⟩ := Exceptional.exceptional_example
  exact ⟨h, fun hm => hne ((SphereGroups.full_iff (by decide) h).mpr hm)⟩

end
end FromAxioms.SphereCases
