import math.WardRadialShape

/-!
# The conserved time column at an axial separation

Each derivative of an off-diagonal entry in its own spatial direction
has the same value. Their sum determines the longitudinal derivative.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

open WilsonAxes
open scoped ContDiff

def partialEntry (G : Form) (i : Index) (z : Four) :=
  fderiv ℝ (fun w => G w i last) z (WilsonAxes.axis i)

structure Conserved (G : Form) : Prop where
  cov : Covariant G
  smooth : ∀ z, z ≠ 0 → ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z
  div : ∀ z, z ≠ 0 → ∑ i, partialEntry G i z = 0

variable {G : Form} {u r : ℝ} {i : Index}

theorem axis_diff (r : ℝ) : HasDerivAt along (WilsonAxes.axis last) r := by
  unfold along
  simpa only [one_smul] using (hasDerivAt_id' r).smul_const (WilsonAxes.axis last)

theorem Conserved.smooth_axis (h : Conserved G) (p : 0 < u) (i j : Index) :
    ContDiffAt ℝ 2 (fun t => G (along (√t)) i j) u := by
  apply (h.smooth _ (along_ne (sqrt_pos.mpr p)) i j).comp u
    (f:=fun t => along (√t))
  exact (contDiffAt_id.sqrt p.ne').smul contDiffAt_const

theorem Conserved.smooth_correction (h : Conserved G) (p : 0 < u) :
    ContDiffAt ℝ 2 (correction G) u :=
  ((h.smooth_axis p 0 0).sub (h.smooth_axis p last last)).div contDiffAt_id p.ne'

theorem Conserved.spatial (h : Conserved G) (p : 0 < r) (b : i ≠ last) :
    partialEntry G i (along r) = -r * correction G (r^2) := by
  let z := fun s : ℝ => along r + s • WilsonAxes.axis i
  have a : z 0 = along r := by simp [z]
  have k : HasDerivAt z (WilsonAxes.axis i) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (WilsonAxes.axis i)).const_add (along r))
  have v : z 0 ≠ 0 := a ▸ along_ne p
  have d := ((h.smooth _ v i last).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 k
  have eq : (fun s => G (z s) i last) =ᶠ[𝓝 (0:ℝ)]
      fun s => -(s*r) * correction G (‖z s‖^2) := by
    filter_upwards [k.continuousAt.eventually_ne v] with s u
    have y : z s i = s := by simp [z,along,WilsonAxes.axis,b]
    have w : z s last = r := by simp [z,along,WilsonAxes.axis,b.symm]
    rw [h.cov.shape u,ite_eq_right b,zero_mul,zero_sub,y,w,neg_mul]
  have l := ((h.smooth_correction (show 0 < ‖z 0‖^2 by
    rw [a,norm_along p]; positivity)).differentiableAt (by norm_num)).hasDerivAt.comp 0 k.norm_sq
  have j := (((hasDerivAt_id' (0:ℝ)).mul_const r).neg.mul l).congr_of_eventuallyEq eq
  have f := d.unique j
  simpa only [Function.comp_apply,Pi.neg_apply,a,norm_along p,one_mul,zero_mul,neg_zero,add_zero,partialEntry] using f

theorem Conserved.long_deriv (h : Conserved G) (p : 0 < r) :
    HasDerivAt (longitudinal G) (3*r*correction G (r^2)) r := by
  have a := h.div _ (along_ne p)
  rw [Fin.sum_univ_four] at a
  rw [h.spatial p (show (0:Index) ≠ last by decide),
    h.spatial p (show (1:Index) ≠ last by decide),
    h.spatial p (show (2:Index) ≠ last by decide)] at a
  have q : partialEntry G last (along r) = 3*r*correction G (r^2) := by
    change _ + partialEntry G last (along r) = 0 at a
    linarith only [a]
  rw [← q]
  exact ((h.smooth _ (along_ne p) last last).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    r (axis_diff r)

theorem Conserved.law (h : Conserved G) : Law (primary G) (correction G) := by
  refine ⟨fun u p => ?_,fun _ p => h.smooth_correction p⟩
  refine ((h.long_deriv (sqrt_pos.mpr p)).comp u ((hasDerivAt_id' u).sqrt p.ne')).congr_deriv ?_
  rw [sq_sqrt p.le]
  have j := sqrt_pos.mpr p
  field_simp

end
end Theory.WardRadial
