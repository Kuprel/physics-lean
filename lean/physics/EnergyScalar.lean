import math.EnergyScalar
import physics.AbelInversion

/-!
# A four-dimensional scalar profile for the energy measure

Integrate the energy twice against radial distance. This sends
its fourth spatial moment to an ordinary line integral, which
has already been inverted on decaying radial functions.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

theorem Admissible.unique (d : Admissible A) :
    ∃! μ, LaplaceTests.Represents (reading A) μ := by
  obtain ⟨μ,r⟩ := d.measure
  exact ⟨μ,r,fun _ h => RadialTrace.unique (d.power.law h) (d.power.law r)⟩

end
end Theory.RadialEnergy
