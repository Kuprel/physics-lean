import math.ResetMode

/-!
# A compact mode and the sign of its stress integrand

Extend the squared quadratic by zero. Both value and first derivative
vanish at the cuts. Its logarithmic derivative is decreasing inside.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def mass := ∫ v in (0:ℝ)..1, pulse v ^ 2

theorem mass_pos : 0 < mass := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (pulse_cont.pow 2).continuousOn
  · exact fun v _ => sq_nonneg _
  · exact ⟨1/2,by norm_num,by norm_num [pulse,q]⟩

end
end Theory.LocalReset
