import math.SignedCone

/-!
# A two-sided wave propagator with zero initial data

The Duhamel integral is a right inverse of the wave operator. In the other
order the defect is precisely the free evolution of both initial traces.
The initial sphere supplies the boundary term in the time derivative.
-/

namespace Theory.Kirchhoff
noncomputable section
open Retarded MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable (s : ℝ) {f g : Scalar}

theorem drive_zero : drive s 0 = 0 := by
  funext x
  simp [drive,primitive,source,density]

theorem drive_initial (f : Scalar) (y : Space) : drive s f (s,y) = 0 := by
  simp [drive,primitive]

theorem impulse_sphere (f : Scalar) (x : Event) :
    impulse s f x = (4*π)⁻¹ * source f x (x.1-s) := by
  have he (p : Plane) :
      density (freeze s f) (s,x.2) (x.1-s) p = density f x (x.1-s) p := by
    rw [density,density,freeze,shell_time s x p]
    rfl
  simp only [impulse,radial,source,he]

theorem drive_dir (hf : ContDiff ℝ ∞ f) (u : Event) :
    dir u (drive s f) = drive s (dir u f) + u.1 • impulse s f := by
  funext x
  have hd := ((primitive_smooth hf).differentiable (by simp) (x,x.1-s)).hasFDerivAt.comp
    (f := fun v : Event => (v,v.1-s)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk ((hasFDerivAt_id (𝕜 := ℝ) x).fst.sub_const s))
  rw [dir,show drive s f = primitive f ∘ (fun v : Event => (v,v.1-s)) from rfl,hd.fderiv]
  change fderiv ℝ (primitive f) (x,x.1-s) (u,u.1) = _
  have he : (u,u.1) = (u,(0:ℝ)) + u.1 • ((0:Event),(1:ℝ)) := by simp
  rw [he,map_add,map_smul,vertex_derivative hf,radius_derivative hf,Pi.add_apply,
    Pi.smul_apply,impulse_sphere]
  rfl

theorem drive_space (hf : ContDiff ℝ ∞ f) {u : Event} (hu : u.1 = 0) :
    dir u (drive s f) = drive s (dir u f) := by
  rw [drive_dir s hf,hu,zero_smul,add_zero]

theorem drive_time (hf : ContDiff ℝ ∞ f) :
    dir T (drive s f) = drive s (dir T f) + impulse s f := by
  rw [drive_dir s hf,show T.1 = 1 from rfl,one_smul]

theorem drive_flat (hf : ContDiff ℝ ∞ f) (u : Event) (y : Space) :
    dir u (drive s f) (s,y) = 0 := by
  simp [drive_dir s hf,drive_initial,initial]

theorem zero_jet (hf : ContDiff ℝ ∞ f) (h₀ : ∀ y, f (s,y) = 0)
    (h₁ : ∀ y, dir T f (s,y) = 0) (u : Event) (y : Space) :
    dir u f (s,y) = 0 := by
  have hs := slice_dir_zero s hf (y := y) (Eventually.of_forall h₀) (u := u - u.1 • T)
    (by simp [T])
  have ht := h₁ y
  simp only [dir,map_sub,map_smul,smul_eq_mul] at ht hs ⊢
  rwa [ht,mul_zero,sub_zero] at hs

theorem recover_zero (hf : ContDiff ℝ ∞ f) (h₀ : ∀ y, f (s,y) = 0)
    (h₁ : ∀ y, dir T f (s,y) = 0) : drive s (wave f) = f := by
  funext x
  have hb : boundary f x (x.1-s) = 0 := by
    have he (p) : edge f x (x.1-s) p = 0 := by
      rw [edge,shell_time s x p,h₀,zero_jet s hf h₀ h₁]
      ring
    simp [boundary,he]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := x.1-s) (f := boundary f x) (f' := fun r => -source (wave f) x r)
    (fun r _ => boundary_deriv hf x r)
    ((source_smooth (smooth_wave hf) x).continuous.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,hb,boundary_zero,zero_sub,neg_inj] at h
  rw [drive,primitive,h,inv_mul_cancel_left₀ (by positivity)]

theorem recover (hf : ContDiff ℝ ∞ f) :
    drive s (wave f) = f - solution s f (dir T f) := by
  have h := solves s hf (smooth_dir T hf)
  have d := recover_zero s (f := f - solution s f (dir T f)) (hf.sub h.regular)
    (fun y => sub_eq_zero.mpr (h.value y).symm)
    (fun y => by rw [dir_sub hf h.regular,Pi.sub_apply,h.speed,sub_self])
  rwa [wave_sub hf h.regular,h.free,sub_zero] at d

/-- There is no spatial compactness or finite-duration hypothesis on f. -/
theorem right_inverse (hf : ContDiff ℝ ∞ f) : wave (drive s f) = f := by
  have hh (u) := smooth_dir u (smooth_dir u hf)
  have e (u : Event) (hu : u.1 = 0) :
      dir u (dir u (drive s f)) = drive s (dir u (dir u f)) := by
    rw [drive_space s hf hu,drive_space s (smooth_dir u hf) hu]
  have h := recover s hf
  rw [wave,drive_sub s (f := dir T (dir T f) - dir X (dir X f) - dir Y (dir Y f))
    (((hh T).sub (hh X)).sub (hh Y)) (hh Z),
    drive_sub s (f := dir T (dir T f) - dir X (dir X f)) ((hh T).sub (hh X)) (hh Y),
    drive_sub s (hh T) (hh X),solution] at h
  rw [wave,e X rfl,e Y rfl,e Z rfl,drive_time s hf,
    dir_add (drive_smooth s (smooth_dir T hf)) (smooth s hf),drive_time s (smooth_dir T hf)]
  linear_combination (norm := abel) h

def propagate (s : ℝ) (f g h : Scalar) := solution s f g + drive s h

def Data (s : ℝ) (f g h u : Scalar) :=
  ContDiff ℝ ∞ u ∧ wave u = h ∧ (∀ y, u (s,y) = f (s,y)) ∧
    ∀ y, dir T u (s,y) = g (s,y)

theorem propagate_data {h : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : Data s f g h (propagate s f g h) := by
  have h₀ := solves s hf hg
  have d := drive_smooth s hh
  refine ⟨h₀.regular.add d,?_,?_,?_⟩
  · rw [propagate,wave_add h₀.regular d,h₀.free,right_inverse s hh,zero_add]
  · intro y
    rw [propagate,Pi.add_apply,h₀.value,drive_initial,add_zero]
  · intro y
    rw [propagate,dir_add h₀.regular d,Pi.add_apply,h₀.speed,drive_flat s hh,add_zero]

theorem driven_cauchy {h : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ∃! u, Data s f g h u := by
  have d := propagate_data s hf hg hh
  refine ⟨_,d,fun u hu => ?_⟩
  funext x
  exact huygens s hu.1 d.1 (hu.2.1.trans d.2.1.symm) x
    (fun _ _ => Eventually.of_forall fun y => (hu.2.2.1 y).trans (d.2.2.1 y).symm)
    (fun y _ => (hu.2.2.2 y).trans (d.2.2.2 y).symm)

end
end Theory.Kirchhoff
