import math.ResetVacuum
import math.ResetMode

/-!
# Removing the short-distance regulator in the local reset stress

At coincident arguments the two derivatives combine to a removable
singularity. Prove both the sign and a bound uniform in the range R.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def integrand (R v w : ℝ) :=
  atten (R*(v-w)/2) * quotient v w / (2*π)

theorem regular_cont (R : ℝ) {d : ℝ} (hd : 0 < d) : Continuous (regular R d) := by
  unfold regular
  refine Continuous.div₀ ((atten_cont.comp ?_).mul continuous_id) (by fun_prop) (fun t => ?_)
  · fun_prop
  · positivity

theorem integrand_cont (R : ℝ) : Continuous (Function.uncurry (integrand R)) := by
  unfold Function.uncurry integrand quotient
  exact ((atten_cont.comp (by fun_prop)).mul (by fun_prop)).div_const _

theorem section_cont (R v : ℝ) : Continuous (integrand R v) :=
  (integrand_cont R).comp (continuous_const.prodMk continuous_id)

theorem limits (R : ℝ) {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ integrand R v w ∧ integrand R v w ≤ 1/π := by
  have ht := atten_bounds (R*(v-w)/2)
  have hq := quotient_bounds hv hw
  unfold integrand
  refine ⟨div_nonneg (mul_nonneg ht.1.le hq.1) (by positivity),?_⟩
  have ha : atten (R*(v-w)/2) * quotient v w ≤ 2 :=
    (mul_le_of_le_one_left hq.1 ht.2).trans hq.2
  field_simp
  linarith

theorem damped (R : ℝ) {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (d : ℝ) :
    regular R d (v-w) * wedge v w =
      integrand R v w * ((v-w)^2 / ((v-w)^2 + d^2)) := by
  rw [regular,factor hv hw,integrand,div_mul_eq_div_div]
  ring

end
end Theory.LocalReset
