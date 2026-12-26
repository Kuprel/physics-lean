import math.MinorProjection
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Splitting a test between two factors

Under the matrix occupation inner product, multiplication on one
side is adjoint to replacing each entry in the other argument by
the sum of two independent formal entries.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

open CompletedFock TensorProduct
open scoped TensorProduct InnerProductSpace

variable {N : ℕ}

abbrev Twin (N : ℕ) := Ring N ⊗[ℂ] Ring N

def first (N : ℕ) : Ring N →ₐ[ℂ] Twin N := Algebra.TensorProduct.includeLeft
def second (N : ℕ) : Ring N →ₐ[ℂ] Twin N := Algebra.TensorProduct.includeRight

def both (f g : Ring N) : Twin N →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun p q => pair f p * pair g q)
    (by intros; simp [inner_add_right, pair,add_mul])
    (by intros; simp [inner_smul_right, pair,mul_assoc])
    (by intros; simp [inner_add_right, pair,mul_add])
    (by intros; simp [inner_smul_right, pair,mul_left_comm]))

def duplicate (N : ℕ) : Ring N →ₐ[ℂ] Twin N :=
  aeval (fun a => first N (X a) + second N (X a))

theorem paired (f g x y : Ring N) :
    both f g (x ⊗ₜ[ℂ] y) = pair f x * pair g y := rfl

theorem first_mul (f g : Ring N) (i : Entry N) (z : Twin N) :
    both f g (first N (X i) * z) = both (pderiv i f) g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add]
  | tmul x y =>
    rw [first,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,paired,paired,pair_X]

theorem second_mul (f g : Ring N) (i : Entry N) (z : Twin N) :
    both f g (second N (X i) * z) = both f (pderiv i g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add]
  | tmul x y =>
    rw [second,Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,paired,paired,pair_X]

theorem pair_one (f : Ring N) :
    pair f 1 = starRingEnd ℂ (constantCoeff f) := by
  have t : pair 1 f = constantCoeff f := by
    rw [pair]
    conv_lhs => lhs; rw [← (show monomial 0 (1:ℂ) = (1:Ring N) by simp)]
    rw [against_monomial]
    simp [weight,constantCoeff]
  rw [← t,pair,pair,inner_conj_symm]

theorem paired_one (f g : Ring N) :
    both f g 1 = pair f 1 * pair g 1 := by
  rw [Algebra.TensorProduct.one_def,paired]

theorem distribute (f g p : Ring N) :
    pair (f*g) p = both f g (duplicate N p) := by
  induction p using MvPolynomial.induction_on generalizing f g with
  | C c =>
    have t : duplicate N (C c) = c • (1:Twin N) := by
      rw [algHom_C]
      exact Algebra.algebraMap_eq_smul_one c
    rw [t,map_smul,paired_one,pair_one,pair_one,
      ← mul_one (C c:Ring N),pair_smul,pair_one,map_mul,map_mul,smul_eq_mul]
  | add p r hp hr =>
    rw [map_add,map_add,← hp,← hr,pair,pair,pair,map_add,inner_add_right]
  | mul_X p i ih =>
    rw [mul_comm p,pair_X,pderiv_mul,map_mul,show duplicate N (X i) =
      first N (X i) + second N (X i) by rw [duplicate,aeval_X],add_mul,map_add,
      first_mul,second_mul,← ih,← ih,pair,pair,pair,map_add,inner_add_left]

end
end Theory.MatrixOscillator.Cycle
