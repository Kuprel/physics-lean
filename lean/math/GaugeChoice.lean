import math.GaugeEquivalence
import math.DrivenWave

/-!
# A global Lorenz gauge with prescribed trace

Solve the wave equation for the gauge function with both traces zero.
The resulting map fixes all components of the potential on the chosen
slice. That trace and the field strength determine the representative
uniquely, even without a current or Maxwell's equations.
-/

namespace Theory.Retarded
noncomputable section
open MaxwellPotential Kirchhoff Filter
open scoped ContDiff

variable {A B : Covector} {χ : Scalar} {s : ℝ}

def project (s : ℝ) (A : Covector) : Covector :=
  A - fderiv ℝ (drive s (divergence A))

theorem project_smooth (s : ℝ) (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (project s A) :=
  ha.sub (gradient_smooth (drive_smooth s (divergence_smooth ha)))

theorem project_lorenz (s : ℝ) (ha : ContDiff ℝ ∞ A) : Lorenz (project s A) := by
  rw [Lorenz,project,div_sub (gradient_smooth (drive_smooth s (divergence_smooth ha))) ha,
    gradient_div,right_inverse s (divergence_smooth ha),sub_self]

theorem project_fixed (s : ℝ) (h : Lorenz A) : project s A = A := by
  rw [project,show divergence A = 0 from h,drive_zero]
  have ht : fderiv ℝ (0 : Scalar) = 0 := funext fun x => (hasFDerivAt_const (0:ℝ) x).fderiv
  rw [ht,sub_zero]

theorem project_strength (s : ℝ) (ha : ContDiff ℝ ∞ A) :
    strength (project s A) = strength A := by
  have h := drive_smooth s (divergence_smooth ha)
  rw [project,strength_sub (gradient_smooth h) ha,gradient_curl h,sub_zero]

theorem project_initial (s : ℝ) (ha : ContDiff ℝ ∞ A) (y : Space) :
    project s A (s,y) = A (s,y) := by
  apply ContinuousLinearMap.ext
  intro u
  change A (s,y) u - dir u (drive s (divergence A)) (s,y) = _
  rw [drive_flat s (divergence_smooth ha),sub_zero]

theorem residual_iff (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (la : Lorenz A) (lb : Lorenz B) :
    strength B = strength A ↔ ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ wave χ = 0 ∧ B-A = fderiv ℝ χ := by
  rw [gauge_iff ha hb]
  constructor
  · rintro ⟨χ,hχ,e⟩
    refine ⟨χ,hχ,?_,e⟩
    rw [← gradient_div,← e,div_sub ha hb,show divergence B = 0 from lb,
      show divergence A = 0 from la,sub_self]
  · rintro ⟨χ,hχ,_,e⟩
    exact ⟨χ,hχ,e⟩

/-- The spatial derivatives vanish by restriction to the slice.
The wave equation then determines the final second derivative. -/
theorem free_gradient (hc : ContDiff ℝ ∞ χ) (hw : wave χ = 0)
    (h : ∀ y : Space, fderiv ℝ χ (s,y) = 0) : fderiv ℝ χ = 0 := by
  have hz (u) (y : Space) : dir u χ (s,y) = 0 := by rw [dir,h]; rfl
  have sp (u : Event) (hu : u.1 = 0) (v) (y : Space) :
      dir u (dir v χ) (s,y) = 0 :=
    slice_dir_zero s (smooth_dir v hc) (Eventually.of_forall (hz v)) hu
  have ht (y : Space) : dir T (dir T χ) (s,y) = 0 := by
    have d := congrFun hw (s,y)
    simpa only [wave,Pi.sub_apply,Pi.zero_apply,sp X rfl,sp Y rfl,sp Z rfl,sub_zero] using d
  have d (u : Event) (y : Space) : dir T (dir u χ) (s,y) = 0 := by
    have a := sp (u-u.1 • T) (by simp [T]) T y
    rw [commute hc T u]
    simpa only [dir,map_sub,map_smul,smul_apply,smul_eq_mul,
      show fderiv ℝ (dir T χ) (s,y) T = 0 from ht y,mul_zero,sub_zero] using a
  funext x
  apply ContinuousLinearMap.ext
  intro u
  have k := recover_zero s (smooth_dir u hc) (hz u) (d u)
  rw [wave_dir hc,hw,dir_null,drive_zero] at k
  exact congrFun k.symm x

theorem lorenz_unique (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (la : Lorenz A) (lb : Lorenz B) (hf : strength B = strength A)
    (h : ∀ y : Space, B (s,y) = A (s,y)) : B = A := by
  obtain ⟨χ,hχ,hw,e⟩ := (residual_iff ha hb la lb).mp hf
  apply sub_eq_zero.mp
  rw [e]
  apply free_gradient (s := s) hχ hw
  intro y
  rw [← e,Pi.sub_apply,h,sub_self]

theorem gauge_choice (s : ℝ) (ha : ContDiff ℝ ∞ A) :
    ∃! B : Covector, ContDiff ℝ ∞ B ∧ Lorenz B ∧ strength B = strength A ∧
      ∀ y : Space, B (s,y) = A (s,y) := by
  refine ⟨project s A,⟨project_smooth s ha,project_lorenz s ha,project_strength s ha,
    project_initial s ha⟩,?_⟩
  rintro B ⟨hb,lb,hf,h⟩
  exact lorenz_unique (project_smooth s ha) hb (project_lorenz s ha) lb
    (hf.trans (project_strength s ha).symm) (fun y => (h y).trans (project_initial s ha y).symm)

end
end Theory.Retarded
