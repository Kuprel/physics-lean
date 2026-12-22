import math.AdSLocalConservation

/-!
# Finite conserved total mass

In the quotient for the mass the conformal endpoint would give 0/0.
Define the total instead by integrating a continuous density. Its
agreement with the one-sided limit follows from the radial constraint,
and conservation follows from the reflecting flux.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set Filter Topology MeasureTheory

def regularDensity (s : Evolution) (t x : ℝ) :=
  sin x^3 * cos x^3 * s.A (t,x) *
    (slope s (t,x)^2 + (cos x * dt s.ψ (t,x) / s.speed (t,x))^2)

def total (s : Evolution) (t : ℝ) :=
  ∫ x in (0:ℝ)..(π/2), regularDensity s t x

variable {s : Evolution} {T t x : ℝ} (h : s.solves T)
include h

theorem speed_pos (u : t ∈ Icc (0:ℝ) T) (p : x ∈ Icc (0:ℝ) (π/2)) :
    0 < s.speed (t,x) := mul_pos (pos h u p) (exp_pos _)

theorem velocity_falloff (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    s.velocity (t,x) = cos x^4 * dt s.ψ (t,x) / s.speed (t,x) := by
  rw [eq_div_iff (speed_pos h u (Ioo_subset_Icc_self p)).ne',mul_comm,← (wave h u p).1,phi_time]
  rfl

theorem density_eq (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    density s t x = regularDensity s t x := by
  have a := (speed_pos h u (Ioo_subset_Icc_self p)).ne'
  have b := (co p).ne'
  rw [density,energy,velocity_falloff h u p,regularDensity,slope,dx,dx,phi_space,tan_eq_sin_div_cos]
  field_simp

theorem density_cont (u : t ∈ Icc (0:ℝ) T) :
    ContinuousOn (regularDensity s t) (Icc 0 (π/2)) := by
  have sl : Continuous (fun x => slope s (t,x)) :=
    (slope_continuous s).comp (continuous_const.prodMk continuous_id)
  have mv : Continuous (fun x => dt s.ψ (t,x)) :=
    (smooth_dt (smooth_ψ s)).continuous.comp (continuous_const.prodMk continuous_id)
  intro x p
  exact ((((continuous_sin.pow 3).mul (continuous_cos.pow 3)).continuousAt.mul
    (space_deriv (smooth_A s) t x).continuousAt).mul
    ((sl.pow 2).continuousAt.add (((continuous_cos.mul mv).continuousAt.div
      (space_deriv (smooth_speed s) t x).continuousAt (speed_pos h u p).ne').pow 2))).continuousWithinAt

theorem enclosed (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    (∫ y in (0:ℝ)..x, regularDensity s t y) = mass s t x := by
  have e : Icc (0:ℝ) x ⊆ Icc 0 (π/2) := Icc_subset_Icc_right p.2.le
  have d (y : ℝ) (k : y ∈ Ioo (0:ℝ) x) :
      HasDerivAt (mass s t) (regularDensity s t y) y := by
    have a : y ∈ interiorRadius := ⟨k.1,k.2.trans p.2⟩
    rw [← density_eq h u a]
    exact mass_deriv h u a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.1.le
    (fun _ k => (mass_cont s t ⟨k.1,k.2.trans_lt p.2⟩).continuousWithinAt)
    d (((density_cont h u).mono e).intervalIntegrable_of_Icc p.1.le),center,sub_zero]

theorem total_limit (u : t ∈ Icc (0:ℝ) T) :
    Tendsto (mass s t) (𝓝[<] (π/2)) (𝓝 (total s t)) := by
  have i := (density_cont h u).intervalIntegrable_of_Icc (μ := volume) pi_div_two_pos.le
  have c := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le pi_div_two_pos.le] at c
  have l := (c _ (right_mem_Icc.mpr pi_div_two_pos.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT pi_div_two_pos))
  refine l.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with x p using enclosed h u p

theorem conserved (u : t ∈ Icc (0:ℝ) T) : total s t = total s 0 := by
  have z := total_limit h (left_mem_Icc.mpr (u.1.trans u.2))
  exact sub_eq_zero.mp (tendsto_nhds_unique ((total_limit h u).sub z) (reflecting h u))

theorem mass_le (u : t ∈ Icc (0:ℝ) T) (p : x ∈ Ico (0:ℝ) (π/2)) :
    mass s t x ≤ total s 0 := by
  rw [← conserved h u]
  apply ge_of_tendsto (total_limit h u)
  filter_upwards [Ioo_mem_nhdsLT p.2] with y hy
  exact mass_mono h u p ⟨p.1.trans hy.1.le,hy.2⟩ hy.1.le

theorem total_nonneg (p : 0 ≤ T) : 0 ≤ total s 0 := by
  have e := mass_le h (left_mem_Icc.mpr p) (left_mem_Ico.mpr pi_div_two_pos)
  rwa [center] at e

end
end Theory.AdSConcentration
