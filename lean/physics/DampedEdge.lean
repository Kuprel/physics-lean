import math.DampedEdge
import physics.DampedMixture

/-!
# The threshold of the reduced energy

The transformed measure has the same least support point as the
original mass measure. Its atom there equals the scaled long-time
coefficient, including the case of a zero threshold.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open WilsonInvariant RadialEnergy MassLaplace
variable {A : Data} {μ ν : Measure ℝ} {m : ℝ}

theorem envelope_positive (d : Sixth A) (a : MassUV.Law (scalar A) μ) (h : m ≤ A.rate) :
    Positive (envelope A m) := by
  obtain ⟨ν,r⟩ := reduced_measure d a
  apply (tilt r ((threshold d a r).mpr h)).congr
  intro t _
  simp only [envelope,reduced,factor,mul_assoc]

end
end Theory.DampedRadial
