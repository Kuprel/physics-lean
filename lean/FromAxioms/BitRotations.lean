import FromAxioms.PartOnePremises
import FromAxioms.SphereRecovery

/-!
# Continuous turns of the operational bit

Take the closure of the actual turns joined to the identity. Apply the
weight calculation to that group and put the pole stabilizers back into
the original, possibly disconnected, set of allowed changes.
-/
namespace FromAxioms.BitRotations
open Set Matrix ThreeDimensions Turns G2Form SphereFrame SphereWeights
  PartOnePremises Symmetries
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Set V} {n : ℕ} {c : V} {r : ℝ}
  {T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))}
  (dim : Module.finrank ℝ V = n + 1) (finite : FiniteShape S)
  (paths : AffineBit.SmoothlyTransitive S) (ball : AffineBit.Round S c r T)
  (even : Even n)
local notation "B" => bitTurns S dim T
local notation "G" => closure (pathComponentIn B 1)

include finite paths ball even

theorem weights (large : 4 ≤ n) :
    ∃ (k : ℕ) (W R : Set (EuclideanSpace ℝ (Fin k))), Nonempty (Spectrum G W R) ∧
      (Hexagon W → ∀ h : n = 6, Presentation (h ▸ G)) :=
  SphereRecovery.weight_reduction n even large G (bitGroup_of_pure_paths dim finite paths ball).core.1

theorem rotations (large : 4 ≤ n) :
    G = Matrix.specialOrthogonalGroup (Coord n) ℝ ∨
      ∃ h : n = 6, ∃ O : Matrix (Coord 6) (Coord 6) ℝ,
        Oᵀ * O = 1 ∧ (h ▸ G) = (fun g => O * g * Oᵀ) '' stabilizer := by
  obtain ⟨_,_,_,⟨s⟩,present⟩ := weights dim finite paths ball even large
  rcases full_or_six (bitGroup_of_pure_paths dim finite paths ball).core.1 even s with eq | ⟨h,hex⟩
  · exact .inl eq
  obtain ⟨hs,hne⟩ := Exceptional.exceptional_example
  exact .inr ⟨h,conjugate (present hex h) (seven SphereRecovery.weight_reduction hs hne)⟩

theorem pole_turns :
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, aboutPole R ∈ B) ∨
    ∃ (e : Fin n ≃ Fin 2 × Fin 3) (P : Matrix (Fin n) (Fin n) ℝ), Pᵀ * P = 1 ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
        aboutPole (P * (realify U).submatrix e e * Pᵀ) ∈ B := by
  obtain ⟨trans,sub⟩ := (bitGroup_of_pure_paths dim finite paths ball).core
  by_cases large : 4 ≤ n
  · rcases rotations dim finite paths ball even large with eq | ⟨he,O,ho,eq⟩
    · exact .inl (fun _ hr => sub (eq.symm.subset (aboutPole_mem_rotations hr)))
    subst n
    obtain ⟨P,hP,turn⟩ := exceptional_turns trans O ho (fun g hg => eq.symm.subset ⟨g,hg,rfl⟩)
    exact .inr ⟨idx,P,hP,fun U hU => sub (turn U hU)⟩
  rcases SphereRecovery.turns_from_transitivity n G even trans with all | ⟨e,P,hP,turn⟩
  · exact .inl (fun R hr => sub (all R hr))
  · exact .inr ⟨e,P,hP,fun U hU => sub (turn U hU)⟩

end
end FromAxioms.BitRotations
