import math.QuadrupolePower
import physics.QuadrupoleAverage

/-! # Free test masses, the TT waveform and its radiated power -/
namespace Theory.QuadrupoleSource
open Matrix MeasureTheory SolidAngle QuadrupoleAverage Real Raychaudhuri
open TransverseTrace (M TT value)
open GeodesicVariation (ChartMatrix)
open Curvature (smoothD leviCivita)
open scoped Matrix.Norms.Operator
noncomputable section

namespace Source
variable (s : Source)

variable (G c r : ℝ)

theorem radiation (hG : G ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) (t : ℝ)
    (hd : DifferentiableAt ℝ (deriv (deriv s.Q)) (t-r/c)) :
    s.power G c r t = G/(5*c^5) * ∑ i, ∑ j, (s.jerk (t-r/c) i j)^2 := by
  obtain ⟨hs,ht⟩ := s.jerk_properties _ hd
  let H := s.jerk (t-r/c)
  have e (x : S) : (∑ i, ∑ j, (deriv (fun u => s.wave G c r u x) t i j)^2) =
      (2*G/(r*c^4))^2 * pattern H x := by
    rw [projected H hs ht,s.wave_rate G c r t x hd]
    simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,H]
  have he := angular H hs ht
  change (∫ x, pattern H x ∂σ) / (4*π) = _ at he
  rw [div_eq_iff (by positivity)] at he
  unfold power
  simp_rw [e]
  rw [integral_const_mul, he]
  change _ = G / (5*c^5) * ∑ i, ∑ j, (H i j)^2
  field_simp
  ring

theorem mean_power (hG : G ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0)
    (hd : Differentiable ℝ (deriv (deriv s.Q))) (a b : ℝ) :
    (∫ t in a..b, s.power G c r t)/(b-a) =
      G/(5*c^5) * ((∫ t in a..b, ∑ i, ∑ j, (s.jerk (t-r/c) i j)^2)/(b-a)) := by
  simp_rw [fun t => s.radiation G c r hG hc hr t (hd _)]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

end Source
end
end Theory.QuadrupoleSource
