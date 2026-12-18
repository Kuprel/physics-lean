import math.WaveCauchy

/-!
# Duhamel integral with a signed upper radius

On each finite time interval the cone integral uses a compact parameter
set even for sources extending to spatial infinity. Scaling the radial
coordinate to [0,1] avoids a case distinction at the initial time.
-/

namespace Theory.Kirchhoff
noncomputable section
open Retarded MaxwellPotential Electrodynamics MeasureTheory Set Real
open scoped ContDiff

variable {f g : Scalar}

def primitive (f : Scalar) (z : Event × ℝ) :=
  (4*π)⁻¹ * ∫ r in (0:ℝ)..z.2, source f z.1 r

def drive (s : ℝ) (f : Scalar) (x : Event) := primitive f (x,x.1-s)

private def scaled (f : Scalar) (z : (Event × ℝ) × ℝ × Plane) :=
  density f z.1.1 (z.2.1 * z.1.2) z.2.2

private theorem scaled_reg (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scaled f) :=
  (smooth_density hf).comp
    (f := fun z : (Event × ℝ) × ℝ × Plane => (z.1.1,z.2.1 * z.1.2,z.2.2)) (by fun_prop)

private theorem scaled_int (hf : ContDiff ℝ ∞ f) (z : Event × ℝ) :
    IntegrableOn (fun y => scaled f (z,y)) (domain 1) coneMeasure :=
  slice_int (H := scaled f) (compact_domain 1) (fun _ _ => (scaled_reg hf).contDiffAt)

private theorem unit_interval (hf : ContDiff ℝ ∞ f) (z : Event × ℝ) :
    primitive f z = (4*π)⁻¹ * (z.2 * ∫ y in domain 1, scaled f (z,y) ∂coneMeasure) := by
  rw [domain,setIntegral_prod _ (scaled_int hf z)]
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := (0:ℝ)) (b := 1) (source f z.1) z.2
  rw [zero_mul,one_mul,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at h
  exact congrArg ((4*π)⁻¹ * ·) h.symm

theorem primitive_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitive f) := by
  have hs := smooth_integral (μ := coneMeasure) (H := scaled f) isOpen_univ (compact_domain 1)
    (fun _ _ _ _ => (scaled_reg hf).contDiffAt)
  rw [funext (unit_interval hf)]
  exact contDiff_const.mul (contDiff_snd.mul (contDiffOn_univ.mp hs))

theorem drive_smooth (s : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (drive s f) :=
  (primitive_smooth hf).comp (f := fun x : Event => (x,x.1-s))
    (contDiff_id.prodMk (contDiff_fst.sub contDiff_const))

theorem drive_sub (s : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    drive s (f-g) = drive s f - drive s g := by
  have h (z y) : scaled (f-g) (z,y) = scaled f (z,y) - scaled g (z,y) := by
    simp [scaled,density,mul_sub]
  funext x
  simp only [drive,Pi.sub_apply,unit_interval (f := f-g) (hf.sub hg),unit_interval hf,
    unit_interval hg,h,integral_sub (scaled_int hf _) (scaled_int hg _),mul_sub]

private def fixed (f : Scalar) (R : ℝ) (z : Event × ℝ × Plane) :=
  scaled f ((z.1,R),z.2)

theorem vertex_derivative (hf : ContDiff ℝ ∞ f) (x u : Event) (R : ℝ) :
    fderiv ℝ (primitive f) (x,R) (u,0) = primitive (dir u f) (x,R) := by
  have hs : ContDiff ℝ ∞ (fixed f R) :=
    (scaled_reg hf).comp (f := fun z : Event × ℝ × Plane => ((z.1,R),z.2)) (by fun_prop)
  have hd := ((under_integral (μ := coneMeasure) (H := fixed f R) isOpen_univ (compact_domain 1)
    (fun _ _ _ _ => hs.contDiffAt) (mem_univ x)).const_mul R).const_mul (4*π)⁻¹
  have hi : IntegrableOn (fun y => dx (fixed f R) (x,y)) (domain 1) coneMeasure :=
    slice_int (H := dx (fixed f R)) (compact_domain 1)
      (fun _ _ => dx_smooth hs.contDiffAt)
  have he (y : ℝ × Plane) : dx (fixed f R) (x,y) u = scaled (dir u f) ((x,R),y) := by
    have h := (dx_spec (H := fixed f R) (x := x) (t := y) hs.contDiffAt).unique
      (dx_spec (H := bulk f) (x := x) (t := (y.1 * R,y.2)) (smooth_density hf).contDiffAt)
    rw [h,dx_bulk hf]
    rfl
  have hp := dx_spec (H := primitive f) (x := x) (t := R) (primitive_smooth hf).contDiffAt
  simp only [unit_interval hf] at hp
  change dx (primitive f) (x,R) u = _
  rw [hp.unique hd,smul_apply,smul_apply,ContinuousLinearMap.integral_apply hi,
    unit_interval (smooth_dir u hf)]
  simp only [he,smul_eq_mul]

theorem radius_derivative (hf : ContDiff ℝ ∞ f) (x : Event) (R : ℝ) :
    fderiv ℝ (primitive f) (x,R) (0,1) = (4*π)⁻¹ * source f x R := by
  have hc := (source_smooth hf x).continuous
  have hh := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 R)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (4*π)⁻¹
  exact (((primitive_smooth hf).differentiable (by simp) (x,R)).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (x,r)) R ((hasDerivAt_const R x).prodMk (hasDerivAt_id' R))).unique hh

end
end Theory.Kirchhoff
