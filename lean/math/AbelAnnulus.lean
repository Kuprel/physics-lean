import math.AbelRadius

/-!
# Cancellation at large distances for two radial readings

The area-weighted difference of the two tails is integrable even
when each term has an infinite integral. The only surviving contribution
is an integral between the two original separations.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
def primitive (F : ℝ → ℝ) (a : ℝ) := ∫ u in (1:ℝ)..a, u * F u

def remainder (F : ℝ → ℝ) (a b x : ℝ) :=
  primitive F (radius a x) - primitive F (radius b x)

variable {F : ℝ → ℝ} {a b : ℝ} (c : Profile F)

include c

theorem Profile.weighted : ContinuousOn (fun u => u * F u) (Ioi 0) :=
  continuousOn_id.mul c.continuous

theorem Profile.finite (p : 0 < a) (q : 0 < b) :
    IntervalIntegrable (fun u => u * F u) volume a b :=
  (c.weighted.mono (ordConnected_Ioi.uIcc_subset p q)).intervalIntegrable

theorem Profile.primitive_deriv (p : 0 < a) :
    HasDerivAt (primitive F) (a * F a) a :=
  intervalIntegral.integral_hasDerivAt_right (c.finite zero_lt_one p)
    (c.weighted.stronglyMeasurableAtFilter isOpen_Ioi _ p)
    (c.weighted.continuousAt (isOpen_Ioi.mem_nhds p))

theorem Profile.primitive_diff (p : 0 < a) (q : 0 < b) :
    primitive F b - primitive F a = ∫ u in a..b, u * F u := by
  rw [primitive,primitive,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
    (c.finite zero_lt_one p) (c.finite p q)]

theorem Profile.range (p : 0 < a) (l : a ≤ b) :
    0 ≤ primitive F b - primitive F a ∧
    primitive F b - primitive F a ≤ (b^2 - a^2)/2 * F a := by
  rw [c.primitive_diff p (p.trans_le l)]
  constructor
  · exact intervalIntegral.integral_nonneg l (fun x hx =>
      mul_nonneg (p.le.trans hx.1) (c.nonneg x (p.trans_le hx.1)))
  have t := intervalIntegral.integral_mono_on (g := fun u => u * F a) l
    (c.finite p (p.trans_le l)) ((continuous_id'.mul continuous_const).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_left (c.anti p (p.trans_le hx.1) hx.1) (p.le.trans hx.1))
  rwa [intervalIntegral.integral_mul_const,integral_id] at t

theorem Profile.change (p : 0 < a) (x : ℝ) :
    HasDerivAt (fun y => primitive F (radius a y)) (x * F (radius a x)) x := by
  have h := positive p x
  convert (c.primitive_deriv h).comp x (radius_deriv p x) using 1 <;> try rfl
  field_simp

theorem Profile.derivative (p : 0 < a) (q : 0 < b) (x : ℝ) :
    HasDerivAt (remainder F a b) (x * diff F a b x) x := by
  rw [diff,mul_sub]
  exact (c.change p x).sub (c.change q x)

theorem Profile.tail (p : 0 < a) (l : a ≤ b) : Tendsto (remainder F a b) atTop (𝓝 0) := by
  have h := (c.decay.comp (large a)).const_mul ((b^2 - a^2)/2)
  rw [mul_zero] at h
  apply squeeze_zero_norm _ h
  intro x
  obtain ⟨u,v⟩ := c.range (positive p x) (increasing p.le l x)
  rw [remainder,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg u]
  rw [radius_sq,radius_sq,add_sub_add_right_eq_sub] at v
  exact v

theorem Profile.radial_integral (p : 0 < a) (l : a ≤ b) :
    IntegrableOn (fun x => x * diff F a b x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), x * diff F a b x) = ∫ u in a..b, u * F u := by
  have d (x : ℝ) (_ : x ∈ Ici (0:ℝ)) := c.derivative p (p.trans_le l) x
  have e (x : ℝ) (v : x ∈ Ioi (0:ℝ)) := mul_nonneg (le_of_lt v) (c.drop_pos p l x)
  have h := c.tail p l
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d e h,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d e h,remainder,zero p.le,zero (p.le.trans l),
    zero_sub,neg_sub,c.primitive_diff p (p.trans_le l)]

end
end Theory.RadialTrace
