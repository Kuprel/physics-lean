import math.CompleteReadouts

/-!
# The agreement face of a pair from two ordinary omissions

Order the four readout cells as 01, 10, 00, 11. First omit 01 and
then omit the restriction of 10 to that three-level face. This determines
an embedding of the bit without asking for a separate face identification
for the coarse-grained disagreement test.
-/
namespace Theory.PairReadout
noncomputable section
open Set StateCount CompleteReadouts ModelOperations QuantumTheory

section Composition
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {A : Operations V} {B : Operations W} {R : Operations Z}
  {i : V →ₗ[ℝ] W} {j : W →ₗ[ℝ] Z}

/-- A zero face inside a zero face is the zero face of the sum.
Nonnegativity is needed only on the outer set. -/
theorem compose_faces {p q : Module.Dual ℝ Z} {e : Module.Dual ℝ W}
    (hp : p ∈ R.effects) (hq : q ∈ R.effects)
    (outer : InjOn j B.states ∧ ⇑j '' B.states = {x ∈ R.states | p x = 0})
    (inner : InjOn i A.states ∧ ⇑i '' A.states = {x ∈ B.states | e x = 0})
    (eq : ∀ y ∈ B.states, e y = q (j y)) :
    InjOn (j ∘ₗ i) A.states ∧ ⇑(j ∘ₗ i) '' A.states = {x ∈ R.states | (p+q) x = 0} := by
  have into : MapsTo i A.states B.states :=
    fun _ hx => (inner.2.subset (mem_image_of_mem _ hx)).1
  refine ⟨outer.1.comp inner.1 into,?_⟩
  change (⇑j ∘ ⇑i) '' A.states = _
  rw [image_comp,inner.2]
  ext z
  constructor
  · rintro ⟨y,⟨hy,ey⟩,rfl⟩
    obtain ⟨hz,p0⟩ := outer.2.subset (mem_image_of_mem _ hy)
    exact ⟨hz,by rw [LinearMap.add_apply,p0,← eq _ hy,ey,add_zero]⟩
  · rintro ⟨hz,zero⟩
    rw [LinearMap.add_apply] at zero
    have pp := (R.valid _ hp hz).1
    have pq := (R.valid _ hq hz).1
    obtain ⟨y,hy,rfl⟩ := outer.2.symm.subset ⟨hz,by linarith⟩
    exact ⟨y,⟨hy,by rw [eq _ hy]; linarith⟩,rfl⟩

end Composition

variable {F : ℕ → StateCount.System} (O : Family F)

/-- The two cross outcomes precede the equal outcomes. -/
def order : Fin 4 ≃ Fin 2 × Fin 2 :=
  ((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (@finProdFinEquiv 2 2).symm
end
end Theory.PairReadout
