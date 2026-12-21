import math.AbelRescale

/-!
# The full spatial integral of one mass shell

Each shell gives a pure exponential in the mass after multiplying
its spatial integral by t/π. The estimate for absolute convergence
uses the same representation with one momentum variable.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real MassProfile

variable {m t : ℝ}

theorem shell_line (h : 0 < t) (a : 0 ≤ m) :
    Integrable (fun x => kernel (radius t x) m) ∧
      (∫ x, kernel (radius t x) m) = π/t * exp (-t*m) := by
  obtain ⟨i,e⟩ := stripRay_integral h a
  have k (x : ℝ) : (∫ p, stripRay t m (p,x)) = 2 * kernel (radius t x) m :=
    ray_eq a (positive h x)
  simp_rw [k] at i e
  rw [integral_const_mul] at e
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)) _).mp i,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [e]
  ring

theorem half_ray (h : 0 < t) (a : 0 ≤ m) :
    (∫ p in Ioi (0:ℝ), ray t m p) = kernel t m := by
  have w := ray_eq a h
  rw [even_integral (f := ray t m) (fun x => by rw [ray,ray,even])] at w
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) w

theorem upper (h : 0 < t) (a : 0 ≤ m) :
    kernel t m ≤ 2/t^2 * exp (-(t/2)*m) := by
  have k := half_pos h
  let c := exp (-(t/2)*m) / t
  have z := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr k) 0).const_mul c
  rw [← half_ray h a]
  refine (integral_mono (ray_integrable h m).integrableOn z (fun p => ?_)).trans_eq ?_
  · change exp (-t * radius m p) / t ≤ exp (-(t/2)*m) / t * exp (-(t/2)*p)
    rw [div_mul_eq_mul_div,← exp_add]
    apply div_le_div_of_nonneg_right _ h.le
    apply exp_le_exp.mpr
    have w := (time_le p m).trans_eq (comm p m)
    nlinarith only [mul_le_mul_of_nonneg_left (time_le m p) h.le,mul_le_mul_of_nonneg_left w h.le]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr k),mul_zero,exp_zero]
  unfold c
  ring

end
end Theory.RadialTrace
