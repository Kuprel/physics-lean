import math.UnsolvedTargets

/-!
# Calculus for the compactified Einstein–scalar problem

These lemmas use the radial and temporal derivatives in U32. They work
with the smooth extensions in the statement. Mixed derivatives commute
without an extra evolution or compatibility assumption.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set
open scoped ContDiff

abbrev Smooth (f : Field) := ContDiff ℝ ∞ f

def dx (f : Field) : Field := fun z => radial f z.1 z.2
def dt (f : Field) : Field := fun z => temporal f z.1 z.2

variable {f : Field}

theorem space_deriv (h : Smooth f) (t x : ℝ) :
    HasDerivAt (fun r => f (t,r)) (radial f t x) x := by
  have d := (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  exact d.differentiableAt.hasDerivAt

theorem time_deriv (h : Smooth f) (t x : ℝ) :
    HasDerivAt (fun r => f (r,x)) (temporal f t x) t := by
  have d := (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact d.differentiableAt.hasDerivAt

theorem dx_eq (h : Smooth f) : dx f = fun z => fderiv ℝ f z (0,1) := by
  funext z
  obtain ⟨t,x⟩ := z
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv

theorem dt_eq (h : Smooth f) : dt f = fun z => fderiv ℝ f z (1,0) := by
  funext z
  obtain ⟨t,x⟩ := z
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv

theorem smooth_dx (h : Smooth f) : Smooth (dx f) := by
  rw [dx_eq h]
  exact (h.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem smooth_dt (h : Smooth f) : Smooth (dt f) := by
  rw [dt_eq h]
  exact (h.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem commute (h : Smooth f) : dt (dx f) = dx (dt f) := by
  rw [dt_eq (smooth_dx h),dx_eq (smooth_dt h),dx_eq h,dt_eq h]
  funext z
  have hd := (h.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).differentiable (by simp) z
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
    fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (h.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq _ _

variable (s : Evolution)

theorem smooth_A : Smooth s.A := s.smooth _ (by simp)
theorem smooth_δ : Smooth s.δ := s.smooth _ (by simp)
theorem smooth_ψ : Smooth s.ψ := s.smooth _ (by simp)
theorem smooth_velocity : Smooth s.velocity := s.smooth _ (by simp)

theorem smooth_phi : Smooth s.phi :=
  ((Real.contDiff_cos.comp contDiff_snd).pow 4).mul (smooth_ψ s)

theorem smooth_speed : Smooth s.speed :=
  (smooth_A s).mul (Real.contDiff_exp.comp (smooth_δ s).neg)

theorem phi_space (t x : ℝ) :
    radial s.phi t x =
      cos x^3 * (cos x * radial s.ψ t x - 4*sin x*s.ψ (t,x)) := by
  have d := ((Real.hasDerivAt_cos x).pow 4).mul (space_deriv (smooth_ψ s) t x)
  rw [(space_deriv (smooth_phi s) t x).unique d]
  rw [Pi.pow_apply]
  push_cast
  ring

theorem phi_time (t x : ℝ) :
    temporal s.phi t x = cos x^4 * temporal s.ψ t x :=
  (time_deriv (smooth_phi s) t x).unique ((time_deriv (smooth_ψ s) t x).const_mul (cos x^4))

end
end Theory.AdSConcentration
