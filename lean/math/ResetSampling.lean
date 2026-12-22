import math.ResetProbes

/-!
# The mode is a unit vector and the Poisson probes sample it

Both statements hold in position space on the whole real line.
The mode is continuous across both cuts.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

theorem on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ y ∉ Icc (0:ℝ) 1, f y = 0) :
    (∫ y, f y) = ∫ y in (0:ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

end
end Theory.LocalReset
