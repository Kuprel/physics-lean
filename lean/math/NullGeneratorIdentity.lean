import math.NullModeDerivative

/-!
# Modular generator normalization

At finite boost parameter the full-line canonical pairing is the
antisymmetric part of the one-particle matrix coefficient. Its
derivative is exactly the matrix element of i times the derivative
of the modular group on coherent vectors. This fixes the normalization
of the right-hand localization independently of any entropy bound.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Core

variable (v w : Core) (C D : Cut)

theorem coefficient_zero : v.coefficient w C D 0 = ⟪label C v,label C w⟫_ℂ := by
  rw [coefficient,Cut.boostAt_apply,mul_zero,U_zero,D.T.apply_symm_apply]

end Core

end
end Theory.NullStress
