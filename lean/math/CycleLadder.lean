import math.CycleSlot

/-!
# Two families of matrix polynomials

Both are built from the constant polynomial using entry derivatives.
Once the sign is fixed no coefficient is fitted. Their gradients
commute with the matrix and have the chosen exchange symmetry.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

variable {N n : ℕ} {s : ℂ}

def lift (s : ℂ) (n : ℕ) (f : Ring N) : Ring N :=
  C ((n:ℂ)+1)⁻¹ * ∑ i, ∑ j, X (i,j) * slot s f i j

def family (N : ℕ) (s : ℂ) : ℕ → Ring N
  | 0 => 1
  | n+1 => lift s n (family N s n)

theorem lift_partial {f : Ring N} (h : s*s = 1) (c : Central f) (e : Exchange s f)
    (d : count f = C (n:ℂ) * f) (a b : Fin N) :
    pderiv (a,b) (lift s n f) = slot s f a b := by
  rw [lift,pderiv_mul,pderiv_C,zero_mul,zero_add,partial_sum]
  simp_rw [curl h c e a b]
  change C ((n:ℂ)+1)⁻¹ * (slot s f a b + count (slot s f a b)) = _
  have t : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [slot_count d,add_comm (slot s f a b),← add_one_mul,← map_one (C : ℂ →+* Ring N),
    ← map_add,← mul_assoc,← map_mul,inv_mul_cancel₀ t,map_one,one_mul]

theorem lift_central {f g : Ring N} (c : Central f)
    (h : ∀ i j, pderiv (i,j) g = slot s f i j) : Central g := by
  intro i j
  rw [left,right]
  simp only [h]
  conv_lhs => simp only [slot_right c,right]
  conv_rhs => simp only [slot,left]
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,sum_ite_eq',
    mem_univ,ite_true,mul_sum]
  rw [sum_comm (f := fun r t => X (j,r) * (C s * (X (t,i) * pderiv (t,r) f)))]
  simp only [mul_left_comm,mul_comm]

theorem regular (h : s*s = 1) (N n : ℕ) :
    Central (family N s n) ∧ Exchange s (family N s n) ∧
    count (family N s n) = C (n:ℂ) * family N s n := by
  induction n with
  | zero => simp [family,Central,left,right,Exchange,constant_count]
  | succ n ih =>
    have a := lift_partial h ih.1 ih.2.1 ih.2.2
    rw [family]
    refine ⟨lift_central ih.1 a,?_,?_⟩
    · intro i j r v
      rw [a,a,slot_rows h ih.2.1]
    have t : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [count,a]
    rw [lift,Nat.cast_succ,← mul_assoc,← map_mul,mul_inv_cancel₀ t,map_one,one_mul]

theorem partial_family (h : s*s = 1) (n : ℕ) (a b : Fin N) :
    pderiv (a,b) (family N s (n+1)) = slot s (family N s n) a b := by
  obtain ⟨c,e,d⟩ := regular h N n
  exact lift_partial h c e d a b

theorem lower (h : s*s = 1) (N n : ℕ) :
    gradient (family N s (n+1)) =
    C ((N:ℂ)+s*n) * family N s n := by
  unfold Minor.gradient
  simp only [partial_family h,slot,ite_true,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have a (f : Ring N) : ∑ i, left f i i = count f := rfl
  rw [a,(regular h N n).2.2,map_add,map_mul,map_natCast,map_natCast]
  ring

end
end Theory.MatrixOscillator.Cycle
