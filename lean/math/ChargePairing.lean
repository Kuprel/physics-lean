import Mathlib
import math.Irreducible

/-!
# Differentiating a weak matrix element with a moving test vector
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {f g : ℝ → H} {a : H} {b : ℂ}

theorem weak_pair (p : HasDerivAt f a 0) (q : Continuous g)
    (h : HasDerivAt (fun t => ⟪f 0,g t⟫_ℂ) b 0) :
    HasDerivAt (fun t => ⟪f t,g t⟫_ℂ) (⟪a,g 0⟫_ℂ + b) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have y : Tendsto (fun t : ℝ => g (0+t)) (𝓝[≠] 0) (𝓝 (g 0)) := by
    simp only [zero_add]
    exact (q.tendsto _).mono_left nhdsWithin_le_nhds
  refine ((p.tendsto_slope_zero.inner y).add h.tendsto_slope_zero).congr fun t => ?_
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := H),inner_smul_real_left,
    inner_sub_left,← smul_add,sub_add_sub_cancel]

end
end Theory.ChargeDecay
