import FromAxioms.ResetCAR

/-!
# Auxiliary-mode implementation

In the basis of the auxiliary empty and filled states, the diagonal
blocks of the gate are even and the off-diagonal blocks exchange a
fermion. Tracing out the auxiliary mode gives exactly the reset.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] {a : A}

def swapGate (a : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a*star a, star a; a, -(star a*a)]

theorem swap_adjoint (a : A) : star (swapGate a) = swapGate a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply,swapGate]

theorem swap_inverse (h : Mode a) : swapGate a * swapGate a = 1 := by
  have hd := h.dual.sandwich
  rw [star_star] at hd
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [swapGate,← mul_assoc,h.sandwich,hd, h.car]
  · rw [mul_assoc a,h.dual.square,mul_zero]
    simp
  · rw [mul_assoc (star a),h.square,mul_zero]
    simp

def reduced (a : A) (b : Bool) (Z : A) :=
  let U := swapGate a
  let j : Fin 2 := if b then 1 else 0
  ∑ i, star (U i j) * Z * U i j

theorem dilation (h : Mode a) (b : Bool) :
    star (swapGate a) * swapGate a = 1 ∧ swapGate a * star (swapGate a) = 1 ∧
    reduced a b = reset a b := by
  simp only [swap_adjoint,swap_inverse h,true_and]
  funext Z
  cases b <;> simp [reduced,Fin.sum_univ_two,swapGate,reset,erase,add_comm]


end
end FromAxioms.LocalReset
