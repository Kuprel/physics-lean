import math.AdSScalarMass

/-!
# Differentiating the Einstein constraints

At positive radius, the radial derivative of the mass rate is the
time derivative of the matter density. Combining both wave equations
cancels the mixed terms after multiplication by exp(−δ).
No independent Einstein flux equation is assumed.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

def rate (s : Evolution) (t x : ℝ) := -factor x * temporal s.A t x

def current (s : Evolution) (t x : ℝ) :=
  2 * (s.A (t,x) * s.velocity (t,x)) * s.flux (t,x)

def defect (s : Evolution) (t x : ℝ) :=
  exp (-s.δ (t,x)) * (rate s t x - current s t x)

def source (s : Evolution) (t x : ℝ) :=
  tan x^3 * (temporal s.A t x * energy s (t,x) +
    s.A (t,x) * (2 * radial s.phi t x * temporal (dx s.phi) t x +
      2 * s.velocity (t,x) * temporal s.velocity t x))

variable {s : Evolution} {T t x : ℝ}

theorem time_mass (s : Evolution) (t x : ℝ) :
    HasDerivAt (fun r => mass s r x) (rate s t x) t := by
  rw [rate,neg_mul,← mul_neg]
  exact ((time_deriv (smooth_A s) t x).const_sub 1).const_mul (factor x)

theorem time_density (s : Evolution) (t x : ℝ) :
    HasDerivAt (fun r => density s r x) (source s t x) t := by
  have d := ((time_deriv (smooth_A s) t x).mul
    (((time_deriv (smooth_dx (smooth_phi s)) t x).pow 2).add
      ((time_deriv (smooth_velocity s) t x).pow 2))).const_mul (tan x^3)
  have e : (fun r => density s r x) = fun r =>
      tan x^3 * (s.A (r,x) * (dx s.phi (r,x)^2 + s.velocity (r,x)^2)) := by
    funext r
    rw [density,energy,mul_assoc]
  rw [e]
  convert d using 1 <;> try rfl
  simp only [source,energy,dx,Pi.add_apply,Pi.pow_apply]
  push_cast
  ring

theorem flux_deriv (s : Evolution) (t : ℝ) (p : x ∈ Ico (0:ℝ) (π/2)) :
    HasDerivAt (fun y => s.flux (t,y)) (radial s.flux t x) x :=
  ((((hasDerivAt_tan (cs p).ne').pow 3).mul (space_deriv (smooth_speed s) t x)).mul
    (space_deriv (smooth_dx (smooth_phi s)) t x)).differentiableAt.hasDerivAt

variable (h : s.solves T)
include h

theorem gradient_change (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    temporal (dx s.phi) t x = radial s.speed t x * s.velocity (t,x) +
      s.speed (t,x) * radial s.velocity t x := by
  change dt (dx s.phi) (t,x) = _
  rw [commute (smooth_phi s)]
  have d := (space_deriv (smooth_speed s) t x).mul (space_deriv (smooth_velocity s) t x)
  refine (space_deriv (smooth_dt (smooth_phi s)) t x).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds p.1 p.2] with y e
  exact (wave h u e).1

theorem rate_deriv (u : t ∈ Ioo (0:ℝ) T) (p : x ∈ interiorRadius) :
    HasDerivAt (rate s t) (source s t x) x := by
  have lhs := (((time_deriv (smooth_A s) t x).const_sub 1).const_mul
    (drift x * factor x)).sub ((time_deriv (smooth_dx (smooth_A s)) t x).const_mul (factor x))
  have e := lhs.unique ((time_density s t x).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds u.1 u.2] with v hv
    exact radial_balance h (Ioo_subset_Icc_self hv) p))
  have eq : temporal (dx s.A) t x = radial (dt s.A) t x :=
    congrFun (commute (smooth_A s)) (t,x)
  rw [eq] at e
  rw [← e]
  have d := (factor_deriv p).neg.mul (space_deriv (smooth_dt (smooth_A s)) t x)
  convert d using 1 <;> try rfl
  simp only [Pi.neg_apply,dt]
  ring

theorem speed_space (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    radial s.speed t x = exp (-s.δ (t,x)) *
      (radial s.A t x - s.A (t,x) * radial s.δ t x) := by
  rw [(space_deriv (smooth_speed s) t x).unique (speed_deriv h u p),
    (constraints h u p).1,(constraints h u p).2]
  ring

def currentDeriv (s : Evolution) (t x : ℝ) :=
  2 * ((radial s.A t x * s.velocity (t,x) + s.A (t,x)*radial s.velocity t x) * s.flux (t,x) +
    s.A (t,x) * s.velocity (t,x) * radial s.flux t x)

omit h in
theorem current_deriv (s : Evolution) (t : ℝ) (p : x ∈ Ico (0:ℝ) (π/2)) :
    HasDerivAt (current s t) (currentDeriv s t x) x := by
  have e : current s t = fun y =>
      2 * (s.A (t,y) * s.velocity (t,y) * s.flux (t,y)) := by
    funext y
    rw [current,mul_assoc]
  rw [e]
  exact (((space_deriv (smooth_A s) t x).mul (space_deriv (smooth_velocity s) t x)).mul
    (flux_deriv s t p)).const_mul 2

theorem transport (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    source s t x - currentDeriv s t x =
      radial s.δ t x * (rate s t x - current s t x) := by
  rw [source,currentDeriv,current,rate,gradient_change h u p,speed_space h u p,
    ← (wave h u p).2,(constraints h u p).2,Evolution.flux,Evolution.speed,← factor_simp p]
  ring

theorem constant_defect (u : t ∈ Ioo (0:ℝ) T) (p : x ∈ interiorRadius) :
    HasDerivAt (defect s t) 0 x := by
  have d := (space_deriv (smooth_δ s) t x).neg.exp.mul
    ((rate_deriv h u p).sub (current_deriv s t (Ioo_subset_Ico_self p)))
  convert d using 1 <;> try rfl
  rw [transport h (Ioo_subset_Icc_self u) p]
  simp only [Pi.sub_apply,Pi.neg_apply]
  ring

end
end Theory.AdSConcentration
