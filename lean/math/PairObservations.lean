import math.PairOperators
import math.IdlePorts
import math.ObservedTests

namespace Theory.PairOperators
noncomputable section
open Set StateCount PairTables PairFromModel ThreeDimensions TwoBits PairCenter
open QubitFromModel Laboratory Reconstruction
open scoped Matrix.Norms.Elementwise

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [Group H]
    {ρ : G →* (V →L[ℝ] V)} {S : Set V} {F : ℕ → StateCount.System}
    (M : Model ρ S F H) {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)

section
variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
  (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
  (A : PairAction C (Laboratory.pair L) H)

/-- Both directions refer to the same measured transformations. -/
def Realizes : Prop :=
  ∀ f : Module.End ℝ (F 4).Space,
    f ∈ (observed D 4).changes ↔ ∃ k, ∀ z, A.act k z = f z

omit [TopologicalSpace G] [FiniteDimensional ℝ V] in
theorem locality (first : LocalTableActions.First (tables L) (observed D))
    (right : LocalTableActions.RightIdle (tables L) (observed D))
    (bit : ∀ g, liftChange C hi ρ g ∈ (observed D 2).changes)
    (physical : Realizes D C A) : LocalChanges C (Laboratory.pair L) hi A ρ :=
  LocalTableActions.local_changes (tables L) (observed D) C hi A ρ first right bit
    (fun f hf => (physical f).mp hf)

theorem presentation (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (physical : Realizes D C A)
    (base : (observed D 4).states = normalized C (Laboratory.pair L))
    (center : ∀ g : pairGroup C (Laboratory.pair L) K hi A,
      linear (pairGroup C (Laboratory.pair L) K hi A) g = ⇑g.val) :
    PairExtensions.Presentation (observed D 4) (pairTriple C (Laboratory.pair L) K)
      (linearMaps (pairGroup C (Laboratory.pair L) K hi A)) := by
  refine ⟨by rw [base]; exact pairTriple_injOn _ _ _,?_,?_⟩
  · rintro f ⟨_,⟨g,rfl⟩,eq⟩
    refine ⟨(A.act g).toLinearMap,(physical _).mpr ⟨g,fun _ => rfl⟩,?_⟩
    intro x hx
    rw [base] at hx
    exact (congrFun eq _).symm.trans (onTriples_apply C _ K hi A g hx.2)
  · intro f hf
    obtain ⟨k,hk⟩ := (physical _).mp hf
    let g : pairGroup C (Laboratory.pair L) K hi A := ⟨_,k,rfl⟩
    refine ⟨(linear _ g).toLinearMap,⟨g.val,g.property,(center g).symm⟩,?_⟩
    intro x hx
    rw [base] at hx
    rw [← hk x]
    exact (congrFun (center g) _).trans (onTriples_apply C _ K hi A k hx.2)
end
end
end Theory.PairOperators
