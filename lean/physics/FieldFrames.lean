import math.FieldFrames
import physics.MassiveSpinorField

/-!
# Regulated fields in transported momentum coordinates

An observer A labels the integration variables by the rest coordinates y
and uses physical momentum Λ(A) p(y). Transport the observer, the spin
basis and the imaginary-time displacement together. In these coordinates
the same finite-particle algebra serves every observer. This is passive
frame covariance, with no assertion of a limit of point operators.
-/
namespace Theory.FieldFrames
noncomputable section
open MeasureTheory Matrix SpinFrame SpinorPackets MassiveModes MassiveSpinors
open scoped ComplexConjugate InnerProductSpace

variable {m ε : ℝ}

theorem scalar_value (m : ℝ) (he : 0 < ε) (κ lam : ℂ) (ζ l r : ℝ) :
    (FieldPolynomials.vacuum (scalar m he κ lam 1 (-axis l)
      (scalarStar m he κ lam 1 (-axis r) 1)) +
    ζ * FieldPolynomials.vacuum (scalarStar m he κ lam 1 (-axis r)
      (scalar m he κ lam 1 (-axis l) 1))) / MassiveScalar.normFactor =
    ScalarField.value κ lam ζ (MassiveScalar.packet m he l) (MassiveScalar.packet m he r) := by
  simp only [scalar,scalarStar,FieldPolynomials.two_point,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,innerₛₗ_apply_apply,
    inner_smul_right,inner_axis,ScalarField.value,ScalarField.phi,ScalarField.phiStar,
    ScalarField.particle,ScalarField.anti,MassiveScalar.normFactor]

end
end Theory.FieldFrames
