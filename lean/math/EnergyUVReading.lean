import math.EnergyAngular
import math.EnergyReading

/-!
# The short-distance coefficient of the energy reading

Rescale the spatial offset by time. A sixth-power comparison turns
the local ultraviolet assumption into a common integrable bound on
the full rescaled spatial axis.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

def zoom (A : Data) (t x : ℝ) := t^8 * (x^4*A.field t (t*x))

theorem zoom_formula (A : Data) (p : 0 < t) (x : ℝ) :
    zoom A t x = angular x * ((radius 1 x*t)^8 * A.Y (radius 1 x*t)) := by
  have h := radius_pos zero_lt_one x
  have j : radius 1 x ^ 2 = 1+x^2 := by rw [radius_sq,one_pow]
  have e : radius t (t*x) = radius 1 x*t := by
    apply (sq_eq_sq₀ (radius_pos p _).le (mul_pos h p).le).mp
    rw [radius_sq,mul_pow (radius 1 x),j]
    ring
  rw [zoom,Data.field,e,angular,mul_pow (radius 1 x),
    show radius 1 x^8=(radius 1 x^2)^4 by ring,j]
  field_simp

theorem zoom_bound (d : Sixth A) (p : 0 < t) (x : ℝ) :
    ‖zoom A t x‖ ≤ t^8*A.Y t/(1^2+x^2) := by
  have w := field_pos A p (t*x)
  rw [zoom,Real.norm_of_nonneg (by positivity),show
    t^8 * (x^4*A.field t (t*x)) = t^4*((t*x)^4*A.field t (t*x)) by ring]
  refine (mul_le_mul_of_nonneg_left (fourth_bound d p (t*x)) (by positivity : 0 ≤ t^4)).trans_eq ?_
  rw [show t^2+(t*x)^2=t^2*(1^2+x^2) by ring]
  field_simp

theorem zoom_reading (A : Data) (p : 0 < t) :
    t^2*reading A t = 2/(45*π) * ∫ x in Ioi (0:ℝ), zoom A t x := by
  have e := integral_comp_mul_left_Ioi' (fun r => r^4*A.field t r) 0 p
  rw [mul_zero,smul_eq_mul] at e
  rw [reading,← e,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [zoom]
  ring

theorem zoom_limit (q : Tendsto (fun t => t^8*A.Y t) (𝓝[>] 0) (𝓝 a)) (x : ℝ) :
    Tendsto (fun t => zoom A t x) (𝓝[>] 0) (𝓝 (angular x*a)) := by
  have j : Tendsto (fun t => radius 1 x*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero (radius_pos zero_lt_one x)).ge
  refine ((q.comp j).const_mul (angular x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t p using (zoom_formula A p x).symm

theorem Sixth.reading_uv (d : Sixth A)
    (q : Tendsto (fun t => t^8*A.Y t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t^2*reading A t) (𝓝[>] 0) (𝓝 (a/720)) := by
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have i : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (zoom A t) (volume.restrict (Ioi 0)) := by
    filter_upwards [u] with t p
    have v := field_cont A p
    exact (show Continuous (zoom A t) by unfold zoom; fun_prop).aestronglyMeasurable
  have z := tendsto_integral_filter_of_dominated_convergence _ i
    ((u.and (q.eventually_le_const (lt_add_one a))).mono fun t h => ae_of_all _ fun x =>
      (zoom_bound d h.1 x).trans (div_le_div_of_nonneg_right h.2 (by positivity)))
    (cauchy_finite zero_lt_one (a+1)).integrableOn (ae_of_all _ (zoom_limit q))
  have b := z.const_mul (2/(45*π))
  rw [integral_mul_const,angular_integral,show 2/(45*π)*(π/32*a) = a/720 by field_simp; ring] at b
  exact b.congr' (u.mono fun t p => (zoom_reading A p).symm)

end
end Theory.RadialEnergy
