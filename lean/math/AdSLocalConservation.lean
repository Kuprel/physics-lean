import math.AdSConstraintFlow

/-!
# Local energy flux and the reflecting boundary

The center kills the integration constant in the radial transport
equation. The resulting flux has four powers of cos x at infinity.
The mass difference between any time slice and the initial slice
therefore tends to zero at the conformal boundary.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set Filter Topology MeasureTheory

/-- The radial derivative of φ with the three powers of cosine removed. -/
def slope (s : Evolution) : Field :=
  fun z => cos z.2 * dx s.ψ z - 4*sin z.2*s.ψ z

/-- An expression for the mass flux with no division at either endpoint. -/
def regularFlux (s : Evolution) : Field :=
  fun z => 2*sin z.2^3*cos z.2^4*s.A z * slope s z * dt s.ψ z

theorem slope_continuous (s : Evolution) : Continuous (slope s) :=
  ((continuous_cos.comp continuous_snd).mul (smooth_dx (smooth_ψ s)).continuous).sub
    ((continuous_const.mul (continuous_sin.comp continuous_snd)).mul (smooth_ψ s).continuous)

theorem flux_continuous (s : Evolution) : Continuous (regularFlux s) :=
  ((((continuous_const.mul ((continuous_sin.comp continuous_snd).pow 3)).mul
    ((continuous_cos.comp continuous_snd).pow 4)).mul (smooth_A s).continuous).mul
    (slope_continuous s)).mul (smooth_dt (smooth_ψ s)).continuous

theorem no_flux (s : Evolution) (t : ℝ) : regularFlux s (t,π/2) = 0 := by
  simp [regularFlux]

variable {s : Evolution} {T t x : ℝ}

theorem defect_cont (s : Evolution) (t : ℝ) (p : x ∈ Ico (0:ℝ) (π/2)) :
    ContinuousAt (defect s t) x := by
  have d : ContinuousAt factor x :=
    (continuous_sin.continuousAt.pow 2).div (continuous_cos.continuousAt.pow 4)
      (pow_ne_zero 4 (cs p).ne')
  have r : ContinuousAt (rate s t) x :=
    d.neg.mul (space_deriv (smooth_dt (smooth_A s)) t x).continuousAt
  have b : ContinuousAt (fun y => exp (-s.δ (t,y))) x :=
    continuous_exp.continuousAt.comp (space_deriv (smooth_δ s) t x).continuousAt.neg
  exact b.mul
    (r.sub (current_deriv s t p).continuousAt)

theorem defect_center (s : Evolution) (t : ℝ) : defect s t 0 = 0 := by
  simp [defect,current,rate,factor,Evolution.flux]

variable (h : s.solves T)
include h

theorem rate_eq (u : t ∈ Ioo (0:ℝ) T) (p : x ∈ interiorRadius) :
    rate s t x = current s t x := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.1.le
    (f := defect s t) (f' := fun _ => (0:ℝ))
    (fun _ b => (defect_cont s t ⟨b.1,b.2.trans_lt p.2⟩).continuousWithinAt)
    (fun _ b => constant_defect h u ⟨b.1,b.2.trans p.2⟩)
    (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero,defect_center,sub_zero,defect] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (exp_pos _).ne')

theorem current_eq (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    current s t x = regularFlux s (t,x) := by
  have k : current s t x =
      2*tan x^3*s.A (t,x)*radial s.phi t x*(s.speed (t,x)*s.velocity (t,x)) := by
    rw [current,Evolution.flux]
    ring
  rw [k,← (wave h u p).1,phi_space,phi_time,regularFlux,slope,dx,dt,tan_eq_sin_div_cos]
  have b := co p
  field_simp

theorem local_law (u : t ∈ Ioo (0:ℝ) T) (p : x ∈ interiorRadius) :
    HasDerivAt (fun v => mass s v x) (regularFlux s (t,x)) t := by
  rw [← current_eq h (Ioo_subset_Icc_self u) p,← rate_eq h u p]
  exact time_mass s t x

/-- Integrated conservation is valid at both time endpoints. -/
theorem accumulated (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    mass s t x - mass s 0 x = ∫ v in (0:ℝ)..t, regularFlux s (v,x) := by
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.1
    (fun v _ => (time_mass s v x).continuousAt.continuousWithinAt)
    (fun _ b => local_law h ⟨b.1,b.2.trans_le u.2⟩ p) ?_
  exact ((flux_continuous s).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem reflecting (u : t ∈ Icc (0:ℝ) T) :
    Tendsto (fun x => mass s t x - mass s 0 x) (𝓝[<] (π/2)) (𝓝 0) := by
  have c : Continuous (fun x => ∫ v in (0:ℝ)..t, regularFlux s (v,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x v => regularFlux s (v,x)) ((flux_continuous s).comp continuous_swap) 0 t
  have l := (c.tendsto (π/2)).mono_left (nhdsWithin_le_nhds (s := Iio (π/2)))
  simp only [no_flux,intervalIntegral.integral_zero] at l
  refine l.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with x p using (accumulated h u p).symm

end
end Theory.AdSConcentration
