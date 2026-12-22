import math.NullScalarMode

/-!
# Fourier inversion for the null current

We use angular frequency throughout. The derivative of the scalar
has positive-frequency amplitude p f(p). Fourier inversion vanishes
on the opposite half-line. These are the two ingredients in the
canonical symplectic identity.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

def wave (f : ℝ → ℂ) (u : ℝ) := ∫ p : ℝ, LightFront.unit (-p*u) * f p

namespace Mode

variable (v : Mode)

def current (ℏ u : ℝ) := (κ ℏ:ℂ)/2 * wave v.value u

end Mode

end
end Theory.NullStress
