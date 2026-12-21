import math.AbelLayer

/-!
# A radial momentum integral in the plane

The factor of radial momentum cancels the denominator in the
exponential derivative. The axis value at zero mass is handled by
continuity of the primitive.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

def density (t m p : ℝ) := exp (-t * radius m p) / radius m p

variable {m t x : ℝ}

theorem radial_deriv (m : ℝ) (u : 0 < x) :
    HasDerivAt (radius m) (x / radius m x) x := by
  have z : 0 < m^2+x^2 := by positivity
  have d := (((hasDerivAt_id' x).pow 2).const_add (m^2)).sqrt z.ne'
  simp only [Nat.cast_ofNat,show 2-1 = (1:ℕ) by rfl,pow_one,mul_one] at d
  unfold radius
  convert d using 1 <;> try rfl
  simp only [Pi.pow_apply]
  ring

theorem ray_deriv (h : 0 < t) (m : ℝ) (u : 0 < x) :
    HasDerivAt (fun y => -ray t m y) (x * density t m x) x := by
  have d := (((radial_deriv m u).const_mul (-t)).exp.div_const t).neg
  unfold ray density
  convert d using 1 <;> try rfl
  field_simp

theorem ray_tail (h : 0 < t) (m : ℝ) :
    Tendsto (fun y => -ray t m y) atTop (𝓝 0) := by
  simpa only [Function.comp_def,ray,neg_mul,zero_div,neg_zero] using
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((large m).const_mul_atTop h)).div_const t).neg

theorem polar (h : 0 < t) (a : 0 ≤ m) :
    Integrable (plane (density t m)) ∧
    (∫ z, plane (density t m) z) = 2 * π * (exp (-t*m)/t) := by
  have c : Continuous (fun y => -ray t m y) := by unfold ray radius; fun_prop
  have d (x : ℝ) (v : x ∈ Ioi (0:ℝ)) := ray_deriv h m v
  have e (x : ℝ) (v : x ∈ Ioi (0:ℝ)) : 0 ≤ x * density t m x :=
    mul_nonneg (le_of_lt v) (div_nonneg (exp_pos _).le (sqrt_nonneg _))
  have k := c.continuousWithinAt (s := Ici 0) (x := 0)
  refine ⟨integrable_plane (integrableOn_Ioi_deriv_of_nonneg k d e (ray_tail h m)),?_⟩
  rw [area,integral_Ioi_of_hasDerivAt_of_nonneg k d e (ray_tail h m),
    zero_sub,neg_neg,ray,zero a]

end
end Theory.RadialTrace
