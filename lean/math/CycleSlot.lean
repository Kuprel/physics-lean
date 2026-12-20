import math.CycleDegree

/-!
# A matrix of first derivatives

Multiplication by the entry matrix on either side gives the same
vector of polynomials when the initial gradient commutes with it.
Exchanging row indices of a second derivative then gives either
a symmetric or an antisymmetric tensor.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

variable {N n : ℕ} {f : Ring N} {s : ℂ}

def left (f : Ring N) (i j : Fin N) :=
  ∑ r, X (j,r) * pderiv (i,r) f

def right (f : Ring N) (i j : Fin N) :=
  ∑ r, X (r,i) * pderiv (r,j) f

def Central (f : Ring N) := ∀ i j, left f i j = right f i j

def Exchange (s : ℂ) (f : Ring N) := ∀ a b i j : Fin N,
  pderiv (a,b) (pderiv (i,j) f) = C s * pderiv (i,b) (pderiv (a,j) f)

def slot (s : ℂ) (f : Ring N) (i j : Fin N) :=
  (if i = j then f else 0) + C s * left f i j

theorem slot_right (c : Central f) (s : ℂ) (i j : Fin N) :
    slot s f i j = (if i = j then f else 0) + C s * right f i j := by
  rw [slot,c]

theorem slot_count (e : count f = C (n:ℂ) * f) (s : ℂ) (i j : Fin N) :
    count (slot s f i j) = C (n:ℂ) * slot s f i j := by
  have t : count (left f i j) = C (n:ℂ) * left f i j := by
    rw [left,count_sum,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [exchange_degree,e,pderiv_mul,pderiv_C,zero_mul,zero_add,mul_left_comm]
  rw [slot,count_add,count_scale,t,mul_add,mul_left_comm (C s)]
  split
  · rw [e]
  simp [count]

theorem left_partial (f : Ring N) (a b i j : Fin N) :
    pderiv (a,b) (left f i j) =
      (if j = a then pderiv (i,b) f else 0) +
      ∑ r, X (j,r) * pderiv (a,b) (pderiv (i,r) f) := by
  simp only [left,map_sum,pderiv_mul,sum_add_distrib]
  simp [pderiv_X,Pi.single_apply,ite_and,ite_mul]

theorem right_partial (f : Ring N) (a b i j : Fin N) :
    pderiv (a,b) (right f i j) =
      (if i = b then pderiv (a,j) f else 0) +
      ∑ r, X (r,i) * pderiv (a,b) (pderiv (r,j) f) := by
  simp only [right,map_sum,pderiv_mul,sum_add_distrib]
  simp [pderiv_X,Pi.single_apply,ite_and,ite_mul]

theorem slot_rows (h : s*s = 1) (e : Exchange s f) (a b i j : Fin N) :
    pderiv (a,b) (slot s f i j) = C s * pderiv (i,b) (slot s f a j) := by
  have t : C s * C s = (1:Ring N) := by rw [← map_mul,h,map_one]
  simp only [slot,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,left_partial,
    apply_ite (pderiv (a,b)),apply_ite (pderiv (i,b)),map_zero,mul_add]
  rw [← mul_assoc (C s) (C s),t,one_mul,← mul_assoc (C s) (C s),t,one_mul]
  have v : C s * (∑ r, X (j,r) * pderiv (a,b) (pderiv (i,r) f)) =
      ∑ r, X (j,r) * pderiv (i,b) (pderiv (a,r) f) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [e a b i r,mul_left_comm (C s),← mul_assoc (C s),t,one_mul]
  simp only [v,eq_comm]
  abel


theorem slot_cols (h : s*s = 1) (c : Central f) (e : Exchange s f) (a b i j : Fin N) :
    pderiv (a,b) (slot s f i j) = C s * pderiv (a,j) (slot s f i b) := by
  have t : C s * C s = (1:Ring N) := by rw [← map_mul,h,map_one]
  simp only [slot_right c,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,right_partial,
    apply_ite (pderiv (a,b)),apply_ite (pderiv (a,j)),map_zero,mul_add]
  rw [← mul_assoc (C s) (C s),t,one_mul,← mul_assoc (C s) (C s),t,one_mul]
  have v : C s * (∑ r, X (r,i) * pderiv (a,b) (pderiv (r,j) f)) =
      ∑ r, X (r,i) * pderiv (a,j) (pderiv (r,b) f) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [e a b r j,mul_left_comm (C s),← mul_assoc (C s),t,one_mul,mixed]
  rw [v]
  abel

theorem curl (h : s*s = 1) (c : Central f) (e : Exchange s f) (a b i j : Fin N) :
    pderiv (a,b) (slot s f i j) = pderiv (i,j) (slot s f a b) := by
  rw [slot_rows h e,slot_cols h c e,← mul_assoc,← map_mul,h,map_one,one_mul]

end
end Theory.MatrixOscillator.Cycle
