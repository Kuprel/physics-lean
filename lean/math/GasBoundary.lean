import math.GasProjection

/-!
# The unconditioned boundary law and the observed half-period
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

scoped instance circle_probability : IsProbabilityMeasure (volume : Measure Circle₁) where
  measure_univ := by rw [AddCircle.measure_univ, ENNReal.ofReal_one]

def profile (x : ℝ) := 1 + 1/2 * cos (2*π*x)

theorem profile_pos (x : ℝ) : 0 < profile x := by
  unfold profile
  linarith [neg_one_le_cos (2*π*x)]

@[fun_prop] theorem profile_continuous : Continuous profile := by unfold profile; fun_prop

end
end Theory.TestGas
