import math.ModelOperations

/-!
# Sequential closure of changes

The set of changes in an operations model is a submonoid. Composition
is a consequence of choosing this representation. Membership of the
inverse of a given change is a different property.
-/
namespace Theory.ModelOperations
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Sequential (C : Set (Module.End ℝ V)) : Prop :=
  ∀ f ∈ C, ∀ g ∈ C, f ∘ₗ g ∈ C

theorem sequential_of_submonoid (C : Submonoid (Module.End ℝ V)) :
    Sequential (C : Set (Module.End ℝ V)) :=
  fun _ hf _ hg => C.mul_mem hf hg

/-- Reversibility inside the allowed monoid. This can be tested
independently of the existence of inverses among all linear maps. -/
def Reversible (O : Operations V) : Prop :=
  ∀ f ∈ O.changes, ∃ g ∈ O.changes, f * g = 1 ∧ g * f = 1

/-- A surjection on a spanning set is a linear isomorphism in finite
dimension. This says nothing about which inverse devices are available. -/
theorem bijective_on_span [FiniteDimensional ℝ V] (O : Operations V)
    (sp : Submodule.span ℝ O.states = ⊤) {f : Module.End ℝ V} (hf : f ∈ O.changes) :
    Function.Bijective f := by
  have onto : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← sp]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,_,hy⟩ := (O.onto f hf).symm.subset hx
    exact ⟨y,hy⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩

end Theory.ModelOperations

namespace Theory.Reconstruction
open ModelOperations
theorem composes {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V) :
    Sequential (O.changes : Set (Module.End ℝ V)) :=
  sequential_of_submonoid O.changes

end Theory.Reconstruction
