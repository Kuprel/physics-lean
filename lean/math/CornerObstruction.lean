import math.CornerCertificate

/-!
# A local obstruction to a global scalar maximum

A differentiable lowest branch across the corner has zero slope by
symmetry. Its trace cannot be positive. It is enough to test the vertical
ray within the chamber. No reflection symmetry is needed.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Filter Set Topology
open scoped ComplexConjugate

theorem size_eq_norm (L : Gradient) : size L = ‖L‖ := by
  have p : 0 ≤ size L := Real.sqrt_nonneg _
  apply le_antisymm
  · obtain ⟨w,h,e⟩ := alignment L
    have u := L.le_opNorm w
    rwa [e,h,mul_one,Real.norm_eq_abs,abs_of_nonneg p] at u
  apply L.opNorm_le_bound p
  intro z
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg p (norm_nonneg _)),Real.norm_eq_abs,
    sq_abs,components,mul_pow,size,Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply]
  linear_combination sq_nonneg (z.re * L Complex.I - z.im * L 1)

end
end Theory.SelfDualCorner
