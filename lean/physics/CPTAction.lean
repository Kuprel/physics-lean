import math.CPTAction
import physics.CPTWords

/-! # The CPT transformation on the common invariant field domain -/
namespace Theory.CPT.Wightman
open Submodule CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (W : Wightman F H)

variable [CompleteSpace H]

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
