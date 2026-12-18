import physics.Scales
import math.SurfaceReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open MeasureTheory Set ExperimentalConditions NoetherPotential CovariantDensity
  PalatiniDensity BifurcationCharge

variable {A X : Type*} [CommRing A] [Algebra ℝ A] [MeasurableSpace X]

namespace SurfaceReadings
variable {p : Patch A} {μ : Measure X} {F : X → Patch A} {G c Λ k ℏ kB : ℝ}
  {rate : X → ℝ}

theorem stationary_horizon_geometry (lab : SurfaceExperiment μ F G c Λ rate) :
    ∃ κ : ℝ, κ ≠ 0 ∧ (∀ x, rate x = κ) ∧ ∀ᵐ x ∂μ, Solution (F x) G c Λ 0 κ := by
  apply geometry lab.positive lab.transport
  filter_upwards [lab.localTest] with x h
  exact ⟨h.inverse,h.symmetric,h.volume,h.rods,h.centre,h.change,
    id,Function.injective_id,h.tensor,h.connection,h.chart⟩

open Scales

/-- Apply the geometric formula to the constants in SI units. -/
theorem area_law [IsFiniteMeasure μ] (lab : SurfaceExperiment μ F G_SI c_SI Λ rate) (kB : ℝ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ (∀ x, rate x = κ) ∧
      WaldEntropy.entropy μ (fun x => event (F x) G_SI c_SI Λ 0) hbar_SI kB κ =
        kB * WaldEntropy.area μ / (4 * (G_SI * hbar_SI / c_SI^3)) :=
  area_of_solution (by norm_num [G_SI]) (by norm_num [c_SI]) hbar_pos kB
    (stationary_horizon_geometry lab)
end SurfaceReadings
end
end Theory
