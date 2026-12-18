import math.PhotonCausality
import math.SchwartzMoves

/-!
# An integrable majorant up to the light cone

For a separated pair the test in the second variable and its gradient
vanish at the nearest causal time on the same spatial line. Two mean
value bounds give a quadratic zero with a rapidly decaying coefficient.
There is no compact support or uniform separation requirement.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory Real Metric SpinFrame

def second (g : Scalar) (y : Four) := 2^6 * SchwartzMoves.cost 6 2 g / (1+‖y‖)^6
def major (g : Scalar) (y : Four) := ‖g y‖ + 2 * second g y

theorem second_nonneg (g : Scalar) (y : Four) : 0 ≤ second g y := by
  have a := SchwartzMoves.pos 6 2 g
  unfold second
  positivity

theorem major_nonneg (g : Scalar) (y : Four) : 0 ≤ major g y :=
  add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (second_nonneg _ _))

theorem major_integrable (g : Scalar) : Integrable (major g) := by
  have e : Integrable (fun p : Four => (1 + ‖p‖) ^ (-(6 : ℝ))) volume :=
    integrable_one_add_norm (μ := volume (α := Four)) (by norm_num [Four])
  have i : Integrable (second g) := by
    apply (e.const_mul (2^6 * SchwartzMoves.cost 6 2 g)).congr
    filter_upwards with y
    simp [second,div_eq_mul_inv,Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖)]
  exact (g.integrable.norm.add (i.const_mul 2))

theorem second_bound (g : Scalar) (y : Four) {w : Four} (h : dist w y ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ second g y := by
  rw [dist_eq_norm,norm_sub_rev] at h
  have j : 1 + ‖y‖ ≤ 2*(1+‖w‖) := by linarith [norm_le_norm_sub_add y w,norm_nonneg w]
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,second]
  apply (le_div_iff₀' (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 6)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMoves.weight 6 2 g w) (by positivity)

theorem quadratic (g : Scalar) (y z : Four) (v : g z = 0) (e : fderiv ℝ g z = 0)
    (h : dist z y ≤ 1) : ‖g y‖ ≤ 2 * second g y * dist z y ^ 2 := by
  let d := dist z y
  have c := convex_closedBall y d
  have zy : z ∈ closedBall y d := mem_closedBall.mpr le_rfl
  have dg : Differentiable ℝ (fderiv ℝ g) :=
    (SchwartzMap.fderivCLM ℝ Four ℂ g).differentiable
  have b (w) (hw : w ∈ closedBall y d) : ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ second g y :=
    second_bound g y ((mem_closedBall.mp hw).trans h)
  have a (w) (hw : w ∈ closedBall y d) : ‖fderiv ℝ g w‖ ≤ second g y * (d+d) := by
    have t := c.norm_image_sub_le_of_norm_fderiv_le (fun w _ => dg w) b zy hw
    rw [e,sub_zero,← dist_eq_norm] at t
    apply t.trans
    apply mul_le_mul_of_nonneg_left _ (second_nonneg g y)
    exact (dist_triangle w y z).trans
      (add_le_add (mem_closedBall.mp hw) (by rw [dist_comm]))
  have t := c.norm_image_sub_le_of_norm_fderiv_le (fun w _ => g.differentiable w) a zy
    (mem_closedBall_self dist_nonneg)
  rw [v,sub_zero,← dist_eq_norm,dist_comm] at t
  apply t.trans
  unfold d
  exact le_of_eq (by ring)

theorem suppress {f g : Scalar} (sep : Apart f g) {x y : Four}
    (hx : f x ≠ 0) (hy : g y ≠ 0) :
    ‖g y‖ ≤ major g y * SpinStatistics.interval (y-x) := by
  have s := sep x y hx hy
  obtain ⟨hp,le⟩ := gap_bound s
  have p := second_nonneg g y
  by_cases h : gap (y-x) ≤ 1
  · obtain ⟨z,hz,dz⟩ := boundary s
    have q := quadratic g y z (sep.vanish hx z hz.le) (flat g (sep.vanish hx) hz.le) (dz.le.trans h)
    rw [dz] at q
    exact q.trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) le (sq_nonneg _)
      (major_nonneg g y))
  · have t : 1 ≤ SpinStatistics.interval (y-x) := by nlinarith
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * second g y)).trans
      (le_mul_of_one_le_right (major_nonneg g y) t)

end
end Theory.MaxwellReadings.LightKernel
