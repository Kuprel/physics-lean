import math.PairExtensions
import physics.OperationalFaces

namespace Theory.PairExtensions
noncomputable section
open Set ModelOperations Axioms OperationalFaces ThreeDimensions SwapCnot

variable {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] {L : Operations V} {M : Operations U} {R : Operations W}
    {i : V →ₗ[ℝ] U} {j : U →ₗ[ℝ] W}

theorem nested (inclusion : MapsTo i L.states M.states)
    (inner : A18 L M i) (outer : A18 M R j) (restrict : A19 L R (j ∘ₗ i))
    {f : Module.End ℝ W} (hf : f ∈ R.changes)
    (fix : ⇑f '' (⇑(j ∘ₗ i) '' L.states) = ⇑(j ∘ₗ i) '' L.states) :
    ∃ g ∈ R.changes, ⇑g '' (⇑j '' M.states) = ⇑j '' M.states ∧
      EqOn g f (⇑(j ∘ₗ i) '' L.states) := by
  obtain ⟨a,ha,hf'⟩ := restrict f hf fix
  obtain ⟨b,hb,hb'⟩ := inner a ha
  obtain ⟨g,hg,hg'⟩ := outer b hb
  refine ⟨g,hg,stabilizes hb hg',?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [hf' x hx,LinearMap.comp_apply,LinearMap.comp_apply,hg' _ (inclusion hx),hb' _ hx]

variable {C : W → Pair 2} {G : Set (Module.End ℝ (Pair 2))} {S : Set (Pair 2)}

theorem extension (chart : Presentation R C G)
    (into : MapsTo j M.states R.states) (outer : A18 M R j)
    (big : C '' (⇑j '' M.states) = never00 S)
    (small : ∀ a, a = pole 2 ∨ a = -pole 2 →
      ∃ k : V →ₗ[ℝ] U, MapsTo k L.states M.states ∧ A18 L M k ∧ A19 L R (j ∘ₗ k) ∧
        C '' (⇑(j ∘ₗ k) '' L.states) = twoFace S a) :
    Extends S G := by
  apply transfer chart into.image_subset big
  intro a ha
  obtain ⟨i,hi,inner,restrict,e⟩ := small a ha
  refine ⟨_,?_,e,fun _ hf => nested hi inner outer restrict hf⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hi hx,rfl⟩
end
end Theory.PairExtensions
