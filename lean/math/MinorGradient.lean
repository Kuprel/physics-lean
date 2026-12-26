import math.MinorTranslation

/-!
# The trace derivative lowers the minor order

The coefficient of the first power of a scalar diagonal translation
can be computed either on entries or on the characteristic polynomial.
It multiplies the next smaller minor by the number of available rows.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Finset MvPolynomial

variable {N k : ℕ}

def gradient (f : Ring N) := ∑ i : Fin N, pderiv (i,i) f

theorem grad_add (f g : Ring N) : gradient (f+g) = gradient f + gradient g := by
  simp [gradient,sum_add_distrib]

theorem grad_mul (f g : Ring N) : gradient (f*g) = gradient f * g + f * gradient g := by
  simp only [gradient,pderiv_mul,sum_add_distrib,mul_sum,sum_mul]

theorem grad_const (z : ℂ) : gradient (C z : Ring N) = 0 := by
  simp [gradient]

theorem grad_X (i j : Fin N) :
    gradient (X (i,j) : Ring N) = if i = j then 1 else 0 := by
  simp [gradient,pderiv_X,Pi.single_apply,ite_and,eq_comm]

theorem grad_partial (f : Ring N) (a : Entry N) :
    gradient (pderiv a f) = pderiv a (gradient f) := by
  rw [gradient,gradient,map_sum]
  exact sum_congr rfl fun i _ => mixed _ _ _

def move (N : ℕ) : Ring N →ₐ[ℂ] Polynomial (Ring N) :=
  shift Polynomial.CAlgHom (-Polynomial.X)

theorem move_X (i j : Fin N) :
    move N (X (i,j)) = Polynomial.C (X (i,j)) +
      if i = j then Polynomial.X else 0 := by
  by_cases d : i = j <;> simp [move,shift,d]

theorem const_move (f : Ring N) :
    (move N f).coeff 0 = f := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction f using MvPolynomial.induction_on with
  | C c => simp [algHom_C,Polynomial.algebraMap_apply]
  | add f g a b => simp [a,b]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul,Polynomial.eval_mul,h,move_X]
    split <;> simp

theorem linear_move (f : Ring N) :
    (move N f).coeff 1 = gradient f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algHom_C,Polynomial.algebraMap_apply,grad_const]
  | add f g a b => simp [grad_add,a,b]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul,move_X,mul_add,Polynomial.coeff_add,Polynomial.coeff_mul_C,h,grad_mul,grad_X]
    split
    · rw [Polynomial.coeff_mul_X,const_move,mul_one]
    simp

theorem grad_raw (h : k+1 ≤ N) :
    gradient (raw N (k+1)) = ((N-k:ℕ) : Ring N) * raw N k := by
  rw [← linear_move,move,shifted_raw _ _ h]
  simp only [neg_neg,Polynomial.CAlgHom_apply,← map_natCast Polynomial.C,
    ← map_mul,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    sum_ite_eq,mem_range,ite_eq_left (show 1 < k+1+1 by omega),Nat.add_sub_cancel,
    show N-(k+1)+1 = N-k by omega,Nat.choose_one_right]

theorem raw_zero (N : ℕ) : raw N 0 = 1 := by
  have e := signed (matrix N) (Nat.zero_le N)
  have h := Matrix.charpoly_monic (matrix N)
  have t := h.coeff_natDegree
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at t
  simpa [raw,t] using e.symm

end
end Theory.MatrixOscillator.Minor
