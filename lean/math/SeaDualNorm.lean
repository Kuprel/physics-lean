import math.SlaterNorm
import math.SeaCancellation

/-!
# Norm of the state dual to a power sum

The allowed holes contribute the reciprocals of their factorial
ratios. The pairing with the charge-p trace is p times the squared
vacuum norm, independently of the lower trace products.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Finset CompletedFock
open scoped InnerProductSpace
variable {p n : ℕ}

def mass (n p : ℕ) : ℝ := ∑ j : Fin n with n ≤ j.val+p, ratio p j.val

theorem mass_pos (hn : 0 < n) (hp : 0 < p) : 0 < mass n p :=
  sum_pos (fun _ _ => ratio_pos _ _) ⟨⟨n-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩⟩

theorem weighted_sign (p : ℕ) (j : Fin n) :
    ratio p j.val * unsigned (move p j) = unsigned (base n) := by
  unfold unsigned
  rw [← mul_prod_erase _ (fun i => ((move p j i).factorial:ℝ)) (mem_univ j),
    ← mul_prod_erase _ (fun i => ((base n i).factorial:ℝ)) (mem_univ j),← mul_assoc]
  congr 1
  · rw [same,ratio,div_mul_cancel₀ _ (by positivity)]
    rfl
  · exact prod_congr rfl fun i hi => by rw [other _ (mem_erase.mp hi).1]; rfl

theorem row_pair (hp : 0 < p) (j : Fin n) :
    ⟪embed (term p j),embed (dual n p)⟫_ℂ =
      if n ≤ j.val+p then (ratio p j.val : ℂ) * ⟪embed (sea n),embed (sea n)⟫_ℂ else 0 := by
  rw [dual,map_sum,inner_sum,sum_eq_single_of_mem j (mem_univ _)]
  · split
    next h =>
      rw [term,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,excited,
        det_norm (allowed h),sea_norm]
      congr 1
      rw [mul_left_comm,← Complex.ofReal_mul,weighted_sign]
    next h =>
      rw [term,blocked hp (lt_of_not_ge h),smul_zero,map_zero,inner_zero_left]
  · intro i _ ne
    rw [term,term,map_smul,map_smul,inner_smul_left,inner_smul_right,
      excited_orthogonal hp ne.symm,mul_zero,mul_zero]

theorem dual_norm (n : ℕ) (hp : 0 < p) :
    ⟪embed (dual n p),embed (dual n p)⟫_ℂ =
      (mass n p : ℂ) * ⟪embed (sea n),embed (sea n)⟫_ℂ := by
  conv_lhs => lhs; rw [dual,map_sum]
  rw [sum_inner]
  simp only [row_pair hp,mass,Complex.ofReal_sum,sum_mul,sum_filter]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem trace_pair (hp : 0 < p) (h : p ≤ n) :
    ⟪embed (power n p * sea n),embed (dual n p)⟫_ℂ =
      (p:ℂ) * ⟪embed (sea n),embed (sea n)⟫_ℂ := by
  rw [adjoint,lower_full hp h,map_smul,inner_smul_right]

theorem product_pair {k : ℕ} (hk : 0 < k) (h : k < p) (hp : p ≤ n) (q : Poly (Fin n)) :
    ⟪embed (power n k * q),embed (dual n p)⟫_ℂ = 0 := by
  rw [adjoint,lower_vanish hk h hp,map_zero,inner_zero_right]

end
end Theory.MatrixOscillator.Slater
