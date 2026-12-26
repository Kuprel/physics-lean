import math.CPTWords

/-! # The CPT transformation on the common invariant field domain -/
namespace Theory.CPT.Wightman
open Submodule CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (W : Wightman F H)

/-- Algebraic graph of a generally unbounded smeared field. -/
def graph (a : Letter A) : Submodule ℂ (H × H) :=
  span ℂ (Set.range fun w => (W.ket w,W.ket (a::w)))

theorem apply_word (a : Letter A) (w : Word A) :
    (W.ket w,W.ket (a::w)) ∈ W.graph a := subset_span ⟨w,rfl⟩

theorem adjoint {a : Letter A} {p : H × H} (hp : p ∈ W.graph a) (w : Word A) :
    ⟪W.ket w,p.2⟫_ℂ = ⟪W.ket (F.adj a::w),p.1⟫_ℂ := by
  induction hp using span_induction with
  | mem p h =>
    obtain ⟨u,rfl⟩ := h
    have e : F.adj (F.adj a) = a := Prod.ext (F.invol _) rfl
    simp [W.gram,Fields.dagger,e]
  | zero => simp
  | add p q _ _ x y => simp [inner_add_right, x,y]
  | smul c p _ h => simp [inner_smul_right, h]

theorem functional {a : Letter A} {x y z : H} (hy : (x,y) ∈ W.graph a)
    (hz : (x,z) ∈ W.graph a) : y = z := by
  refine sub_eq_zero.mp (W.cyclic _ fun w => ?_)
  rw [inner_sub_right]
  exact sub_eq_zero.mpr ((W.adjoint hy w).trans (W.adjoint hz w).symm)

variable [CompleteSpace H]

theorem dense_domain (a : Letter A) : Dense {x | ∃ y, (x,y) ∈ W.graph a} := by
  let S := (W.graph a).map (LinearMap.fst ℂ H H)
  have h := full W.cyclic (S := S.topologicalClosure) S.isClosed_topologicalClosure
    (fun w => S.le_topologicalClosure ⟨_,W.apply_word a w,rfl⟩)
  have d : Dense (S : Set H) := by
    intro x
    change x ∈ S.topologicalClosure
    rw [h]
    exact mem_top
  exact d.mono (by rintro _ ⟨⟨x,y⟩,h',rfl⟩; exact ⟨y,h'⟩)

end
end Theory.CPT.Wightman
