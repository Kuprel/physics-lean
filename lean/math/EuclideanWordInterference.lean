import math.EuclideanWordAttenuation
import math.EuclideanWordModes

/-!
# Conditional return probability of a projected superposition
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

namespace Pulse
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Complex
open scoped Real

abbrev evolution (n : ℕ) := Sample.time (cyclic (decay_pos n))

theorem still (n : ℕ) (t : ℝ) : (evolution n).U t ground = ground :=
  Sample.stationary (cyclic (decay_pos n)) t

theorem rotate (n : ℕ) (t : ℝ) :
    (evolution n).U t excited = exp (-(I * n * t)) • excited := by
  rw [← Complex.ofReal_natCast]
  refine Sample.time_line (cyclic (decay_pos n)) (Nat.cast_nonneg n) ?_ _
  change transfer (decay n) (ket 0 1) = Real.exp (-(n:ℝ)) • ket 0 1
  rw [move,← Complex.coe_smul]
  apply WithLp.ofLp_injective
  simp [ket,decay]

theorem at_pi (n : ℕ) : (evolution n).U π excited = (-1:ℂ)^n • excited := by
  rw [rotate,show -(I * (n:ℂ) * π) = n * (-(π:ℂ) * I) by ring,
    exp_natCast_mul,neg_mul,exp_neg,exp_pi_mul_I,inv_neg,inv_one]

theorem prepared : click ground = (1/2:ℂ) • (ground + excited) := by
  rw [ground,excited,read]
  apply WithLp.ofLp_injective
  simp [ket]

theorem chance : ‖click ground‖^2 = 1/2 := by
  rw [ground,read,norm_sq]
  norm_num

def probability (n : ℕ) (t : ℝ) :=
  ‖click ((evolution n).U t (click ground))‖ ^ 2 / ‖click ground‖ ^ 2

theorem probability_bounds (n : ℕ) (t : ℝ) :
    0 ≤ probability n t ∧ probability n t ≤ 1 := by
  have k := (click.le_of_opNorm_le_of_le click_bound
    ((evolution n).U t |>.norm_map (click ground)).le).trans (one_mul _).le
  refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  apply (div_le_iff₀ (by rw [chance]; norm_num : 0 < ‖click ground‖ ^ 2)).mpr
  rw [one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) k _

theorem bright (n : ℕ) : probability (2*n) π = 1 := by
  have e : (evolution (2*n)).U π (click ground) = click ground := by
    rw [prepared,map_smul,map_add,still,at_pi,pow_mul,neg_one_sq,one_pow,one_smul]
  rw [probability,e,projection,chance]
  norm_num

theorem dark (n : ℕ) : probability (2*n+1) π = 0 := by
  have e : (evolution (2*n+1)).U π (click ground) = (1/2:ℂ) • (ground - excited) := by
    rw [prepared,map_smul,map_add,still,at_pi,pow_succ,pow_mul,neg_one_sq,one_pow,
      one_mul,neg_smul,one_smul,sub_eq_add_neg]
  have d : click (ground - excited) = 0 := by
    rw [show ground - excited = ket 1 (-1) by
      apply WithLp.ofLp_injective
      simp [ground,excited,ket],read,add_neg_cancel,zero_div]
    rfl
  rw [probability,e,map_smul,d,smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]

end Pulse

end
end Theory.EuclideanWord
