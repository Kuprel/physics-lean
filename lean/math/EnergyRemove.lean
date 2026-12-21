import math.EnergyMajorant
import math.EnergyMoment

/-!
# Removing the spatial weight and the time increment together

Choose the time step itself as the Gaussian coefficient. An
integrable Cauchy kernel independent of the step controls the
entire family of difference quotients.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

def rateTerm (A : Data) (t h r : ℝ) :=
  (sixthTerm A h t r - sixthTerm A h (t+h) r)/h

theorem rate_formula (A : Data) (t h r : ℝ) :
    rateTerm A t h r = exp (-h*r^2) * (r^6*((A.field t r-A.field (t+h) r)/h)) := by
  unfold rateTerm sixthTerm
  ring

theorem rate_bound (A : Data) (p : 0 < t) {h : ℝ} (e : 0 < h) (q : h ≤ 1) (r : ℝ) :
    ‖rateTerm A t h r‖ ≤ (t+1)*(t^7*A.X t)/(t^2+r^2) := by
  obtain ⟨v,z,c⟩ := quotient A p r e
  have b := p.trans z.1
  have a := slope_nonneg A b r
  have m : exp (-h*r^2) ≤ 1 := exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e.le) (sq_nonneg _))
  rw [rate_formula,c,mul_left_comm (r^6) v,Real.norm_of_nonneg (by positivity),mul_div_assoc]
  exact (mul_le_of_le_one_left (by positivity) m).trans
    (mul_le_mul (z.2.le.trans (by linarith)) (slope_bound A p z.1.le r)
      (by positivity) (by positivity))

theorem rate_limit (A : Data) (p : 0 < t) (r : ℝ) :
    Tendsto (fun h => rateTerm A t h r) (𝓝[>] 0) (𝓝 (t*(r^6*slopeAt A t r))) := by
  have y := (clock_derivative A p r).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have k : Tendsto (fun h : ℝ => exp (-h*r^2)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun h : ℝ => exp (-h*r^2)) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have g := k.mul (y.const_mul (-r^6))
  rw [show 1*(-r^6*(-t*slopeAt A t r)) = t*(r^6*slopeAt A t r) by ring] at g
  refine g.congr fun h => ?_
  rw [rate_formula,smul_eq_mul]
  ring

theorem removal (d : Sixth A) (p : 0 < t) :
    Tendsto (fun h => (moment6 A h t - moment6 A h (t+h))/h) (𝓝[>] 0)
      (𝓝 (t * ∫ r in Ioi (0:ℝ), r^6*slopeAt A t r)) := by
  rw [← integral_const_mul]
  have u : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := eventually_mem_nhdsWithin
  have m : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable
      (rateTerm A t h) (volume.restrict (Ioi 0)) := by
    filter_upwards [u] with h e
    exact (((sixth_finite d p e).sub (sixth_finite d (add_pos p e) e)).div_const h).integrableOn.aestronglyMeasurable
  have y := tendsto_integral_filter_of_dominated_convergence _ m
    ((u.and (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))).mono
      fun _ w => ae_of_all _ (rate_bound A p w.1 w.2))
    (cauchy_finite p ((t+1)*(t^7*A.X t))).integrableOn (ae_of_all _ (rate_limit A p))
  apply y.congr'
  filter_upwards [u] with h e
  unfold rateTerm
  rw [integral_div,integral_sub (sixth_finite d p e).integrableOn
    (sixth_finite d (add_pos p e) e).integrableOn]
  rfl

end
end Theory.RadialEnergy
