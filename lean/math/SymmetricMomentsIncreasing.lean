import math.SymmetricMomentsCurve

/-!
# Continuity and monotonicity of the upper edge

As the outer pair approaches equality the largest feasible inner
ratio rises to one. The endpoint itself corresponds to one atom.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}

theorem ceiling_one (a b : ℝ) : ceiling a b 1 = 1 := by
  simp [ceiling,radius,arcosh_zero]

theorem relative_fall (p : 0 < a) (q : a < b) :
    AntitoneOn (fun t => cosh (a*t) / cosh (b*t)) (Ici 0) := by
  let D := fun t => (a*sinh (a*t)*cosh (b*t) - b*sinh (b*t)*cosh (a*t)) / cosh (b*t)^2
  have deriv (t : ℝ) : HasDerivAt (fun z => cosh (a*z) / cosh (b*z)) (D t) t := by
    convert! ((velocity a t).cosh.div (velocity b t).cosh (cosh_pos _).ne') using 1
    unfold D
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Ici _)
    (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (deriv t).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro t (u : 0 < t)
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have i := mul_nonneg p.le (sinh_nonneg_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right q.le u.le)))
  rw [sinh_sub] at i
  have j := mul_nonneg (mul_nonneg (sub_nonneg.mpr q.le)
    (sinh_nonneg_iff.mpr (mul_pos (p.trans q) u).le)) (cosh_pos (a*t)).le
  linarith only [i,j]

theorem ceiling_ratio (a : ℝ) (p : 0 < b) (h : 0 < y) (k : y ≤ 1) :
    ceiling a b y = (cosh (a*radius b y) / cosh (b*radius b y))^2 := by
  rw [radius_eq p h k,div_pow,sq_sqrt (by positivity),ceiling]
  field_simp

theorem ceiling_mono (p : 0 < a) (q : a < b) : MonotoneOn (ceiling a b) (Ioc 0 1) := by
  intro x hx y hy l
  have k := p.trans q
  have u := radius_nonneg k hx.1 hx.2
  have v := radius_nonneg k hy.1 hy.2
  have w : radius b y ≤ radius b x := by
    apply div_le_div_of_nonneg_right _ k.le
    apply strictMonoOn_arcosh.monotoneOn
    · exact sqrt_pos.mpr (one_div_pos.mpr hy.1)
    · exact sqrt_pos.mpr (one_div_pos.mpr hx.1)
    exact sqrt_le_sqrt (one_div_le_one_div_of_le hx.1 l)
  rw [ceiling_ratio a k hx.1 hx.2,ceiling_ratio a k hy.1 hy.2]
  exact pow_le_pow_left₀ (div_pos (cosh_pos _) (cosh_pos _)).le
    (relative_fall p q v u w) _

theorem ceiling_cont (a b : ℝ) : ContinuousOn (ceiling a b) (Ioc 0 1) := by
  have h : ContinuousOn (fun y : ℝ => √(1/y)) (Ioc 0 1) :=
    (continuousOn_const.div continuousOn_id (fun y (hy : y ∈ Ioc (0:ℝ) 1) => hy.1.ne')).sqrt
  have r : ContinuousOn (radius b) (Ioc 0 1) :=
    (continuousOn_arcosh.comp h
      (fun _ hy => one_le_sqrt.mpr ((one_le_div hy.1).mpr hy.2))).div_const b
  exact continuousOn_id.mul ((continuous_cosh.comp_continuousOn
    ((continuousOn_const (c:=a)).mul r)).pow 2)

end
end Theory.SymmetricMoments
