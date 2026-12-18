import math.PairTables

/-! # Lifting a group action to a weighted space -/
namespace Theory.PairTables
open Set StateCount BitCoords
noncomputable section
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {S : Set V} {A : StateCount.System}
  (C : WeightedChart A S) (hi : (interior S).Nonempty) (ρ : G →* (V →L[ℝ] V))

theorem lift_eval (g : G) (x : A.Space) :
    bitEquiv C hi (liftChange C hi ρ g x) =
      ((bitEquiv C hi x).1, ρ g (bitEquiv C hi x).2) :=
  (bitEquiv C hi).apply_symm_apply _

theorem lift_mul (g h : G) : liftChange C hi ρ (g * h) =
    liftChange C hi ρ g * liftChange C hi ρ h := by
  apply LinearMap.ext
  intro x
  apply (bitEquiv C hi).injective
  rw [Module.End.mul_apply,lift_eval,lift_eval,lift_eval,map_mul]
  rfl

theorem lift_one : liftChange C hi ρ 1 = 1 := by
  apply LinearMap.ext
  intro x
  apply (bitEquiv C hi).injective
  rw [lift_eval,map_one]
  rfl

/-- Surjectivity of the presentation by a group suffices. No topology
or closedness condition on the set of transformations is needed. -/
theorem lift_inverses {S' : Set (Module.End ℝ A.Space)}
    (all : ∀ f, f ∈ S' ↔ ∃ g, liftChange C hi ρ g = f) :
    ∀ f ∈ S', ∃ h ∈ S', f * h = 1 ∧ h * f = 1 := by
  intro f hf
  obtain ⟨g,rfl⟩ := (all f).mp hf
  refine ⟨liftChange C hi ρ g⁻¹,(all _).mpr ⟨_,rfl⟩,?_,?_⟩
  · rw [← lift_mul,mul_inv_cancel,lift_one]
  · rw [← lift_mul,inv_mul_cancel,lift_one]

end
end Theory.PairTables
