import math.ResetDerivative
import math.ResetFlux

/-!
# From replacing one occupation to its point-split stress

If p projects onto the normalized pulse, the new covariance is
(1−p) P (1−p) + b p. Subtracting P gives two cross terms and a
real multiple of p. Leave the real part of P applied to the pulse
arbitrary. It cancels before either differentiation or taking limits.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def seaPulse (K r : ℝ → ℝ) (v : ℝ) : ℂ :=
  r v - (smear K pulse v : ℂ) * Complex.I

end
end Theory.LocalReset
