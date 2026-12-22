import math.DampedMixture
import physics.EnergyInversion

/-!
# Damped energy readings are positive Laplace transforms

The positivity tests involve only finite sums of readings, so they
pass through the integral over mass without a moment at time zero.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ}

theorem reduced_positive (d : Sixth A) (a : MassUV.Law (scalar A) μ) : Positive (reduced A) := by
  refine (mixture a 0).congr fun t p => ?_
  rw [reduced,moment_zero,d.inversion a p]

theorem reduced_measure (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    ∃ ν, Represents (reduced A) ν := represent (reduced_positive d a)

end
end Theory.DampedRadial
