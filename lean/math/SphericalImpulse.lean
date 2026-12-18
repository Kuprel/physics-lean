import math.MaxwellCalculus

/-!
# Propagation from an initial time slice

The signed radius t − s allows propagation in both directions in time.
The factor of the radius and the constant in the solid angle measure
are fixed by the normalization of the initial velocity. No decay or
support assumption on the initial data is needed.
-/

namespace Theory.Kirchhoff
noncomputable section
open Retarded MaxwellPotential Electrodynamics MeasureTheory Set Real
open scoped ContDiff

variable {f g : Scalar} (s : ℝ)

def freeze (s : ℝ) (f : Scalar) (x : Event) := f (s,x.2)

theorem frozen (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (freeze s f) :=
  hf.comp (f := fun x : Event => (s,x.2)) (contDiff_const.prodMk contDiff_snd)

theorem stationary (hf : ContDiff ℝ ∞ f) : dir T (freeze s f) = 0 := by
  funext x
  exact (time_derivative (frozen s hf) x.2 x.1).unique (hasDerivAt_const x.1 (f (s,x.2)))

theorem along (hf : ContDiff ℝ ∞ f) (x u : Event) :
    HasDerivAt (fun r : ℝ => f (x + r • u)) (dir u f x) 0 := by
  have h : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have d := (hf.differentiable (by simp) (x + (0:ℝ) • u)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) h
  simpa only [zero_smul,add_zero,dir,Function.comp_def] using d

theorem freeze_dir (hf : ContDiff ℝ ∞ f) {u : Event} (hu : u.1 = 0) :
    dir u (freeze s f) = freeze s (dir u f) := by
  funext x
  apply (along (frozen s hf) x u).unique
  have h (r : ℝ) : (s,x.2) + r • u = (s,(x + r • u).2) := by
    apply Prod.ext <;> simp [hu]
  simpa only [freeze,h] using along hf (s,x.2) u

def radial (s : ℝ) (f : Scalar) (x : Event) :=
  (4 * π)⁻¹ * source f (s,x.2) (x.1-s)

def impulse (s : ℝ) (f : Scalar) := radial s (freeze s f)

private def kernel (s : ℝ) (f : Scalar) (z : Event × Plane) :=
  density f (s,z.1.2) (z.1.1-s) z.2

private theorem kernel_reg (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (kernel s f) :=
  (smooth_density hf).comp (f := fun z : Event × Plane => ((s,z.1.2),z.1.1-s,z.2))
    (by fun_prop)

theorem radial_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial s f) := by
  have hs := smooth_integral (μ := solid) (H := kernel s f) isOpen_univ compact_angles
    (fun _ _ _ _ => (kernel_reg s hf).contDiffAt)
  exact contDiff_const.mul (contDiffOn_univ.mp hs)

theorem smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (impulse s f) :=
  radial_smooth s (frozen s hf)

private theorem integrable (hf : ContDiff ℝ ∞ f) (x : Event) :
    IntegrableOn (fun p => kernel s f (x,p)) rectangle solid :=
  slice_int (H := kernel s f) compact_angles (fun _ _ => (kernel_reg s hf).contDiffAt)

theorem radial_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    radial s (f-g) = radial s f - radial s g := by
  funext x
  have h (p) : kernel s (f-g) (x,p) = kernel s f (x,p) - kernel s g (x,p) := by
    simp [kernel,density,mul_sub]
  change (4*π)⁻¹ * (∫ p in rectangle, kernel s (f-g) (x,p) ∂solid) = _
  simp only [h,integral_sub (integrable s hf x) (integrable s hg x),mul_sub]
  rfl

theorem impulse_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    impulse s (f-g) = impulse s f - impulse s g :=
  radial_sub s (frozen s hf) (frozen s hg)

private theorem dx_kernel (hf : ContDiff ℝ ∞ f) (x : Event) {u : Event}
    (hu : u.1 = 0) (p : Plane) :
    dx (kernel s f) (x,p) u = kernel s (dir u f) (x,p) := by
  have h : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have d := (dx_spec (H := kernel s f) (x := x + (0:ℝ) • u) (t := p)
    (kernel_reg s hf).contDiffAt).comp_hasDerivAt (0:ℝ) h
  simp only [zero_smul,add_zero,Function.comp_def] at d
  apply d.unique
  have he (r : ℝ) : kernel s f (x + r • u,p) =
      sin p.1 * ((x.1-s) * f (onCone (s,x.2) (x.1-s) p + r • u)) := by
    have a : (s,(x + r • u).2) = (s,x.2) + r • u := by
      apply Prod.ext <;> simp [hu]
    simp only [kernel,density,Prod.fst_add,Prod.smul_fst,hu,smul_zero,add_zero,a,onCone]
    rw [add_right_comm]
  simp_rw [he]
  exact ((along hf _ u).const_mul _).const_mul _

theorem radial_dir (hf : ContDiff ℝ ∞ f) {u : Event} (hu : u.1 = 0) :
    dir u (radial s f) = radial s (dir u f) := by
  funext x
  have hd := (under_integral (μ := solid) (H := kernel s f) isOpen_univ compact_angles
    (fun _ _ _ _ => (kernel_reg s hf).contDiffAt) (mem_univ x)).const_mul (4*π)⁻¹
  have hi : IntegrableOn (fun p => dx (kernel s f) (x,p)) rectangle solid :=
    slice_int (H := dx (kernel s f)) compact_angles
      (fun _ _ => dx_smooth (kernel_reg s hf).contDiffAt)
  change fderiv ℝ (fun y => (4*π)⁻¹ * ∫ p in rectangle, kernel s f (y,p) ∂solid) x u = _
  rw [hd.fderiv,smul_apply,ContinuousLinearMap.integral_apply hi]
  simp only [dx_kernel s hf x hu,smul_eq_mul]
  rfl

theorem spatial (hf : ContDiff ℝ ∞ f) {u : Event} (hu : u.1 = 0) :
    dir u (impulse s f) = impulse s (dir u f) := by
  rw [impulse,radial_dir s (frozen s hf) hu,freeze_dir s hf hu]
  rfl

theorem initial (f : Scalar) (y : Space) : impulse s f (s,y) = 0 := by
  simp [impulse,radial,source,density]

theorem spatial_initial (hf : ContDiff ℝ ∞ f) {u : Event} (hu : u.1 = 0) (y : Space) :
    dir u (impulse s f) (s,y) = 0 := by
  rw [spatial s hf hu,initial]

end
end Theory.Kirchhoff
