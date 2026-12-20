import math.CycleLadder

/-!
# Convolution of the two signed polynomial families

Absorb a sign per degree into the alternating family. The two
differentiated convolutions have the same recurrence except for
the sign of the diagonal term.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

variable {N : ℕ} {s : ℂ}

def tower (N : ℕ) (s : ℂ) (n : ℕ) := C (s^n) * family N s n

def conv (f g : ℕ → Ring N) (n : ℕ) :=
  ∑ a ∈ range (n+1), f a * g (n-a)

def mark (f g : ℕ → Ring N) (n : ℕ) (i j : Fin N) :=
  conv (fun a => pderiv (i,j) (f a)) g n

theorem tower_zero (N : ℕ) (s : ℂ) : tower N s 0 = 1 := by simp [tower,family]

theorem tower_degree (h : s*s = 1) (N n : ℕ) :
    count (tower N s n) = C (n:ℂ) * tower N s n := by
  rw [tower,count_scale,(regular h N n).2.2,mul_left_comm]

theorem tower_partial (h : s*s = 1) (n : ℕ) (i j : Fin N) :
    pderiv (i,j) (tower N s (n+1)) =
      (if i = j then C s * tower N s n else 0) + left (tower N s n) i j := by
  rw [tower,pderiv_mul,pderiv_C,zero_mul,zero_add,partial_family h,slot,mul_add]
  congr 1
  · split
    · rw [tower,← mul_assoc,← map_mul,pow_succ',map_mul,mul_assoc]
    rw [mul_zero]
  rw [← mul_assoc,← map_mul,pow_succ,mul_assoc,h,mul_one,left,left,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [tower,pderiv_mul,pderiv_C,zero_mul,zero_add,mul_left_comm]

theorem conv_swap (f g : ℕ → Ring N) (n : ℕ) : conv f g n = conv g f n := by
  rw [conv,conv,← sum_range_reflect (fun a => f a * g (n-a)) (n+1)]
  apply sum_congr rfl
  intro a ha
  have e := mem_range_succ_iff.mp ha
  rw [show n+1-1-a = n-a by omega,Nat.sub_sub_self e,mul_comm]

theorem partial_conv (f g : ℕ → Ring N) (n : ℕ) (i j : Fin N) :
    pderiv (i,j) (conv f g n) = mark f g n i j + mark g f n i j := by
  rw [mark,mark,conv_swap _ f]
  simp only [conv,map_sum,pderiv_mul,sum_add_distrib]

theorem mark_next (h : s*s = 1) (g : ℕ → Ring N) (n : ℕ) (i j : Fin N) :
    mark (tower N s) g (n+1) i j =
      (if i = j then C s * conv (tower N s) g n else 0) +
      ∑ r, X (j,r) * mark (tower N s) g n i r := by
  rw [mark,conv,sum_range_succ']
  simp only [tower_zero,Derivation.map_one_eq_zero,zero_mul,add_zero,
    Nat.succ_sub_succ_eq_sub,tower_partial h,add_mul,sum_add_distrib]
  congr 1
  · split <;> simp [*,conv,mul_sum,mul_assoc]
  simp only [left,mark,conv,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end
end Theory.MatrixOscillator.Cycle
