import math.LightFrontScale
import math.LightFrontBoost

/-!
# Scalar Fourier transform with angular frequencies

The transform sends real position wave functions to wave functions
invariant under conjugation and momentum reversal. We check the
normalization and the intertwining on Schwartz functions and pass to
the full one-dimensional Hilbert space.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open scoped SchwartzMap FourierTransform

def parity : Waves ℝ →ₗᵢ[ℂ] Waves ℝ :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

theorem parity_ae (x : Waves ℝ) : ⇑(parity x) =ᵐ[volume] fun t => x (-t) :=
  Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg volume)

end
end Theory.LightFront
