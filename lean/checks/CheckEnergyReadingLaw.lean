import checks.CheckEnergyLateral
import math.EnergyReading

/-!
# Positive mass readings from the matched energy density

The angular coefficient, the sixth moment and the final fourth
moment all refer to the given matched refinement. The calculation
does not suppose positivity of the limiting energy rate.
-/
namespace WilsonPublicCheck.Energy
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open RadialEnergy Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem admissible : Admissible M.radialData :=
  ⟨power M,spatial_continuous M,fun _ => spatial_drops M⟩

def energyReading := RadialEnergy.reading M.radialData

theorem reading_eq {t : ℝ} (p : 0 < t) :
    energyReading M t = 2/(45*Real.pi) * (t *
      ∫ r in Ioi (0:ℝ), r^4*M.excess (Real.sqrt (t^2+r^2))) := by
  have h (r : ℝ) : M.radialData.field t r = M.excess (Real.sqrt (t^2+r^2)) :=
    M.radial_excess (WilsonInvariant.radius_pos p r)
  simp only [energyReading,RadialEnergy.reading,h]

theorem reading_measure : ∃ μ, LaplaceTests.Represents (energyReading M) μ :=
  (admissible M).measure

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.admissible
#print axioms WilsonPublicCheck.Energy.energyReading
#print axioms WilsonPublicCheck.Energy.reading_eq
#print axioms WilsonPublicCheck.Energy.reading_measure
