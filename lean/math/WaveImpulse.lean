import math.SphericalImpulse

/-!
# The homogeneous wave equation from spherical integration

The angular identity giving the retarded Green formula also determines
the second time derivative of the initial-velocity propagator. It works
for negative radii and at the centre of the sphere.
-/

namespace Theory.Kirchhoff
noncomputable section
open Retarded MaxwellPotential Electrodynamics MeasureTheory Set Real
open scoped ContDiff

variable {f g : Scalar} (s : ℝ)

theorem zero_radial : radial s 0 = 0 := by
  funext x
  simp [radial,source,density]

theorem zero_impulse : impulse s 0 = 0 := zero_radial s

theorem impulse_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    impulse s (f+g) = impulse s f + impulse s g := by
  rw [← sub_eq_iff_eq_add,← impulse_sub s (f := f+g) (hf.add hg) hg,add_sub_cancel_right]

private theorem step (hf : ContDiff ℝ ∞ f) (hz : dir T f = 0)
    (x : Event) (r : ℝ) (p : Plane) :
    HasDerivAt (fun t => density f x t p) (edge f x r p) r := by
  let y := onCone x r p
  have hg : HasDerivAt (fun t => f (onCone x t p)) (dir (shift p - T) f y) r :=
    ((hf.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt
      (f := fun t => onCone x t p) r (radius_step x p r)
  have he : dir (shift p - T) f y = dir (shift p + T) f y := by
    have ht : fderiv ℝ f y T = 0 := congrFun hz y
    simp [dir,map_sub,map_add,ht]
  rw [he] at hg
  simpa only [one_mul] using! ((hasDerivAt_id' r).mul hg).const_mul (sin p.1)

theorem spherical_rate (hf : ContDiff ℝ ∞ f) (hz : dir T f = 0)
    (x : Event) (r : ℝ) :
    HasDerivAt (source f x) (boundary f x r) r := by
  let H := fun z : ℝ × Plane => density f x z.1 z.2
  have hs : ContDiff ℝ ∞ H :=
    (smooth_density hf).comp (f := fun y : ℝ × Plane => (x,y))
      (contDiff_const.prodMk contDiff_id)
  have hd := (under_integral (μ := solid) (H := H) isOpen_univ compact_angles
    (fun _ _ _ _ => hs.contDiffAt) (mem_univ r)).hasDerivAt
  have hi : IntegrableOn (fun p => dx H (r,p)) rectangle solid :=
    slice_int compact_angles (fun _ _ => dx_smooth hs.contDiffAt)
  have he (p : Plane) : dx H (r,p) 1 = edge f x r p :=
    (dx_spec (x := r) (t := p) (H := H) hs.contDiffAt).hasDerivAt.unique (step hf hz x r p)
  rw [ContinuousLinearMap.integral_apply hi] at hd
  simp_rw [he] at hd
  exact hd

theorem velocity (hf : ContDiff ℝ ∞ f) (x : Event) :
    dir T (impulse s f) x = (4*π)⁻¹ * boundary (freeze s f) (s,x.2) (x.1-s) := by
  apply (time_derivative (smooth s hf) x.2 x.1).unique
  have h := (spherical_rate (frozen s hf) (stationary s hf) (s,x.2) (x.1-s)).comp
    x.1 ((hasDerivAt_id' x.1).sub_const s)
  simpa only [mul_one] using! h.const_mul (4*π)⁻¹

theorem acceleration (hf : ContDiff ℝ ∞ f) :
    dir T (dir T (impulse s f)) = -radial s (wave (freeze s f)) := by
  funext x
  apply (time_derivative (smooth_dir T (smooth s hf)) x.2 x.1).unique
  have h := (boundary_deriv (frozen s hf) (s,x.2) (x.1-s)).comp
    x.1 ((hasDerivAt_id' x.1).sub_const s)
  simp only [velocity s hf,Pi.neg_apply,radial]
  simpa only [mul_one,mul_neg] using! h.const_mul (4*π)⁻¹

theorem velocity_initial (hf : ContDiff ℝ ∞ f) (y : Space) :
    dir T (impulse s f) (s,y) = f (s,y) := by
  rw [velocity s hf,sub_self,boundary_zero]
  rw [inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem acceleration_initial (hf : ContDiff ℝ ∞ f) (y : Space) :
    dir T (dir T (impulse s f)) (s,y) = 0 := by
  simp [acceleration s hf,radial,source,density]

theorem impulse_wave (hf : ContDiff ℝ ∞ f) : wave (impulse s f) = 0 := by
  let a := freeze s f
  have h : ContDiff ℝ ∞ a := frozen s hf
  have hh (u : Event) := smooth_dir u (smooth_dir u h)
  have d (u : Event) (hu : u.1 = 0) :
      dir u (dir u (impulse s f)) = radial s (dir u (dir u a)) := by
    rw [impulse,radial_dir s h hu,radial_dir s (smooth_dir _ h) hu]
  unfold wave
  rw [acceleration s hf,d X rfl,d Y rfl,d Z rfl]
  unfold wave
  rw [radial_sub s (f := dir T (dir T a) - dir X (dir X a) - dir Y (dir Y a))
      (((hh T).sub (hh X)).sub (hh Y)) (hh Z),
      radial_sub s (f := dir T (dir T a) - dir X (dir X a)) ((hh T).sub (hh X)) (hh Y),radial_sub s (hh T) (hh X)]
  have ht : dir T a = 0 := stationary s hf
  rw [ht,dir_null,zero_radial]
  abel

end
end Theory.Kirchhoff
