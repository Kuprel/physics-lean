import math.BMNWrapAgreement
import math.BMNWrapPrecision

/-!
# The two complex forward factors give the finite-size energy
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real MeasureTheory
open Complex (I)

/-- The leading amplitudes in (63), (65), (66) of arXiv:0807.0399.
q is the charge Q in the paper, x the real integration variable.
Powers of the coupling are stripped off throughout. -/
def propagation (q x : ℝ) : ℂ := 16/((x:ℂ)^2+(q:ℂ)^2)^2

def incoming (q x : ℝ) : ℂ :=
  3*(x:ℂ)^2-6*I*q*x+6*I*x-3*(q:ℂ)^2+6*q-4

def outgoing (q x : ℝ) : ℂ :=
  3*(x:ℂ)^2+6*I*q*x-6*I*x-3*(q:ℂ)^2+6*q-4

def scalarPart (q x : ℝ) : ℂ :=
  incoming q x/outgoing q x*(16/(box (q+1) x:ℂ))

def matrixPart (q x : ℝ) : ℂ :=
  5184*(q:ℂ)^2*(3*(x:ℂ)^2+3*(q:ℂ)^2-4)^2 /
    (((x:ℂ)^2+(q:ℂ)^2)^2*((3*(x:ℂ)-3*I*q+3*I)^2-3)^2)

def forward (q x : ℝ) := -propagation q x * scalarPart q x * matrixPart q x

theorem incoming_norm (q x : ℝ) :
    incoming q x * outgoing q x = (box (q-1) x:ℂ) := by
  unfold incoming outgoing box depth
  push_cast
  linear_combination -36*((q:ℂ)-1)^2*(x:ℂ)^2*Complex.I_sq

theorem denominator_eq (q x : ℝ) :
    (3*(x:ℂ)-3*I*q+3*I)^2-3 = 3*incoming q x := by
  unfold incoming
  linear_combination 9*((q:ℂ)-1)^2*Complex.I_sq

theorem product (q x : ℝ) : forward q x = (mirror q x:ℂ) := by
  rw [forward,propagation,scalarPart,matrixPart,denominator_eq,mirror]
  push_cast
  rw [← incoming_norm,show (3:ℂ)*x^2+3*(q:ℂ)^2-4 = 3*((x:ℂ)^2+(q:ℂ)^2)-4 by ring]
  by_cases e : incoming q x = 0
  · simp [e]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  linear_combination
    (-147456*(q:ℂ)^2*(3*((x:ℂ)^2+(q:ℂ)^2)-4)^2*((x:ℂ)^2+(q:ℂ)^2)⁻¹^4*
      (box (q+1) x:ℂ)⁻¹*(outgoing q x)⁻¹*(incoming q x)⁻¹)*(mul_inv_cancel₀ e)

theorem real_part (q x : ℝ) :
    (forward q x).re = mirror q x ∧ (forward q x).im = 0 := by
  simp [product]

theorem worldsheet :
    HasSum (fun m : ℕ => (∫ x, (forward ((m:ℝ)+1) x).re)/(2*π))
      (gaugeCoeff-asymptoticCoeff) := by
  have e : gaugeCoeff-asymptoticCoeff = shift := by
    rw [← coefficients_equal,stringCoeff,has_sum.tsum_eq,add_sub_cancel_left]
  simp only [e,product,Complex.ofReal_re]
  exact has_sum

end
end Theory.PlaneWave.Wrapping
