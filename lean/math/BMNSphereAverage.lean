import math.BMNSphereContractions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaging a quadratic expression in an interference pattern
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real MeasureTheory
def mean (f : ℝ → ℝ) := (∫ σ in -π..π, f σ) / (2*π)

theorem harmonic {k : ℕ} (hk : 0 < k) (d : ℝ) :
    (∫ σ in -π..π, cos ((k:ℝ)*σ+d)) = 0 := by
  have p : 0 < (k:ℝ) := by positivity
  have a (x : ℝ) : HasDerivAt (fun s : ℝ => sin ((k:ℝ)*s+d)/(k:ℝ))
      (cos ((k:ℝ)*x+d)) x := by
    have t : HasDerivAt (fun s => (k:ℝ)*s+d) (k:ℝ) x := by
      simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul (k:ℝ)).add_const d)
    apply (t.sin.div_const _).congr_deriv
    field_simp
  have c : Continuous (fun s => cos ((k:ℝ)*s+d)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => sin ((k:ℝ)*s+d)/(k:ℝ)) (fun x _ => a x) (c.intervalIntegrable _ _),
    show (k:ℝ)*π+d = ((k:ℝ)*(-π)+d)+k*(2*π) by ring,
    sin_add_nat_mul_two_pi,sub_self]

theorem integrate {k : ℕ} (hk : 0 < k) (A B C d : ℝ) :
    mean (fun σ => A + B*cos ((k:ℝ)*σ+d) + C*cos ((k:ℝ)*σ+d)^2) = A+C/2 := by
  have f : (fun σ : ℝ => A + B*cos ((k:ℝ)*σ+d) + C*cos ((k:ℝ)*σ+d)^2) =
      fun σ => A+C/2 + B*cos ((k:ℝ)*σ+d) +
        C/2*cos ((↑(2*k):ℝ)*σ+2*d) := by
    funext σ
    rw [cos_sq,show 2*((k:ℝ)*σ+d) = (↑(2*k):ℝ)*σ+2*d by push_cast; ring]
    ring
  have c : Continuous (fun σ : ℝ => A+C/2) := continuous_const
  have e : Continuous (fun σ : ℝ => B*cos ((k:ℝ)*σ+d)) := by fun_prop
  have l : Continuous (fun σ : ℝ => C/2*cos ((↑(2*k):ℝ)*σ+2*d)) := by fun_prop
  have m : Continuous (fun σ : ℝ => A+C/2+B*cos ((k:ℝ)*σ+d)) := c.add e
  rw [f,mean,intervalIntegral.integral_add (m.intervalIntegrable _ _) (l.intervalIntegrable _ _),
    intervalIntegral.integral_add (c.intervalIntegrable _ _) (e.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    harmonic hk,harmonic (by omega),intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem polynomial_mean {n : ℕ} (hn : 0 < n) (p : Pair) (A B C : ℝ) :
    mean (fun σ => A + B*p.pattern n σ + C*p.pattern n σ^2) =
      A+2*C*p.a^2*p.b^2 := by
  have f : (fun σ => A + B*p.pattern n σ + C*p.pattern n σ^2) =
      fun σ => A + (B*(2*p.a*p.b))*cos ((↑(2*n):ℝ)*σ+(p.φ-p.ψ)) +
        (C*(2*p.a*p.b)^2)*cos ((↑(2*n):ℝ)*σ+(p.φ-p.ψ))^2 := by
    funext σ
    unfold Pair.pattern
    push_cast
    ring
  rw [f,integrate (by omega)]
  ring

end
end Theory.PlaneWave.Sphere
