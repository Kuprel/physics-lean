import math.NullScalarProbe

/-!
# Localized scalar smearings

The real rapidity packet paired with any real transverse wave belongs
to the closed wedge subspace. First test the two strip edges against
Schwartz functions. Then pass to an arbitrary transverse indicator in
the one-particle norm.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

open LightFrontShell ModularStrip

theorem tensor_cont (r : Longitudinal) : Continuous (tensor (Y:=Plane) r) := by
  suffices LipschitzWith ‖r‖₊ (tensor (Y:=Plane) r) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have e : tensor r (x-y) = tensor r x - tensor r y := by
    apply tensor_inner_ext
    intro f g
    rw [inner_sub_right,tensor_inner,tensor_inner,tensor_inner,inner_sub_right,mul_sub]
  rw [dist_eq_norm,dist_eq_norm,← e,coe_nnNorm]
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := tensor_inner r r (x-y) (x-y)
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [mul_pow]
  exact_mod_cast h

end
end Theory.NullStress
