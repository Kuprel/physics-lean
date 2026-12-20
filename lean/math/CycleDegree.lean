import math.MinorProjection

/-!
# Degree and entry derivatives in the matrix ring

Euler contraction counts the number of entries in a homogeneous
polynomial. Replacing one entry by another preserves the count.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

variable {N : ℕ}

def count (f : Ring N) := ∑ i : Fin N, ∑ j : Fin N, X (i,j) * pderiv (i,j) f

theorem count_add (f g : Ring N) : count (f+g) = count f + count g := by
  simp [count,mul_add,sum_add_distrib]

theorem count_mul (f g : Ring N) : count (f*g) = count f * g + f * count g := by
  simp only [count,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  simp only [mul_assoc, mul_left_comm]

theorem count_sum {ι : Type} (s : Finset ι) (v : ι → Ring N) :
    count (∑ i ∈ s, v i) = ∑ i ∈ s, count (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [count]
  | insert _ _ h ih => rw [sum_insert h,sum_insert h,count_add,ih]

theorem count_scale (c : ℂ) (f : Ring N) : count (C c * f) = C c * count f := by
  rw [count_mul,show count (C c : Ring N) = 0 by simp [count],zero_mul,zero_add]

theorem count_X (a b : Fin N) : count (X (a,b):Ring N) = X (a,b) := by
  simp [count,pderiv_X,Pi.single_apply,ite_and,mul_ite]

theorem partial_sum (a b : Fin N) (V : Fin N → Fin N → Ring N) :
    pderiv (a,b) (∑ i, ∑ j, X (i,j) * V i j) =
      V a b + ∑ i, ∑ j, X (i,j) * pderiv (a,b) (V i j) := by
  simp only [map_sum,pderiv_mul,sum_add_distrib]
  simp [pderiv_X,Pi.single_apply,ite_and,ite_mul]

theorem exchange_degree (f : Ring N) (a b i j : Fin N) :
    count (X (a,b) * pderiv (i,j) f) = X (a,b) * pderiv (i,j) (count f) := by
  rw [count_mul,count_X]
  have e : pderiv (i,j) (count f) = pderiv (i,j) f + count (pderiv (i,j) f) := by
    unfold count
    rw [partial_sum i j (fun a b => pderiv (a,b) f)]
    simp only [mixed (i,j)]
  rw [e,mul_add]

theorem constant_count (N : ℕ) : count (1:Ring N) = 0 := by simp [count]

theorem grad_sum (s : Finset ℕ) (v : ℕ → Ring N) :
    gradient (∑ i ∈ s, v i) = ∑ i ∈ s, gradient (v i) := by
  unfold Minor.gradient
  simp only [map_sum]
  rw [sum_comm]

end
end Theory.MatrixOscillator.Cycle
