import math.CPTSpin

/-! # Spinor components under a complex boost and a half-turn -/
namespace Theory.CPT
open Complex
open scoped ComplexConjugate Real
noncomputable section

namespace Spin
variable (s : Spin)

def endpoint := (π : ℂ)/2 * I

theorem positive : s.weight endpoint = s.sign := by
  have e : exp (-endpoint) = -I := by
    rw [exp_neg,endpoint,exp_pi_div_two_mul_I,inv_I]
  simp [weight,e,show exp endpoint = I from exp_pi_div_two_mul_I,sign,right,pow_add]

theorem negative : s.weight (-endpoint) = (-1)^s.left := by
  have e : exp (-endpoint) = -I := by
    rw [exp_neg,endpoint,exp_pi_div_two_mul_I,inv_I]
  simp [weight,e,show exp endpoint = I from exp_pi_div_two_mul_I,left,pow_add]

end Spin

end
end Theory.CPT
