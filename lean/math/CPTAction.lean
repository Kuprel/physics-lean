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
  | add p q _ _ x y => simp [x,y]
  | smul c p _ h => simp [h]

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

/-- Θ φ(f) Θ⁻¹ is the phase times the adjoint field at f(−x), on the
cyclic domain. Both input and output vectors are transformed. -/
theorem field {a : Letter A} {p : H × H} (hp : p ∈ W.graph a) :
    (W.theta p.1,conj (F.spin a.1).phase • W.theta p.2) ∈ W.graph (F.adj (reflect a)) := by
  induction hp using span_induction with
  | mem p h =>
    obtain ⟨w,rfl⟩ := h
    have e : F.scale (a::w) = (F.spin a.1).phase * F.scale w := rfl
    simp only [W.on_words,image,e,smul_smul,← mul_assoc,Spin.unit,one_mul]
    exact Submodule.smul_mem _ (F.scale w) (W.apply_word _ (F.mirror w))
  | zero =>
    have hz : W.theta 0 = 0 := norm_eq_zero.mp (by rw [W.theta.norm,norm_zero])
    simp [hz]
    exact Submodule.zero_mem _
  | add p q _ _ x y =>
    simpa only [Prod.fst_add,Prod.snd_add,W.theta.add,smul_add,Prod.mk_add_mk]
      using Submodule.add_mem _ x y
  | smul c p _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,W.theta.smul,smul_comm (conj (F.spin a.1).phase)
      (conj c)]
    exact Submodule.smul_mem _ (conj c) h

end
end Theory.CPT.Wightman
