import checks.CheckEnergyThreshold
import physics.EnergyInversion

/-!
# The energy in the matched Wilson limit at every positive time

The inner integral is over ordinary energies larger than the mass.
The same outer measure was read from the spatial fourth moment.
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

open Real
variable {t : ℝ}

theorem inner_finite (p : 0 < t) {m : ℝ} (h : 0 ≤ m) :
    IntegrableOn (fun E => (√(E^2-m^2))^5*exp (-t*E)) (Ioi m) :=
  RadialShell.finite 2 p h

theorem outer_finite (p : 0 < t) :
    Integrable (fun m => ∫ E in Ioi m, (√(E^2-m^2))^5*exp (-t*E)) (masses M) :=
  RadialShell.kernel_finite (law M) 2 p

theorem inversion (p : 0 < t) :
    M.excess t = ∫ m, (∫ E in Ioi m, (√(E^2-m^2))^5*exp (-t*E)) ∂(masses M) := by
  rw [← M.radial_excess p]
  exact (admissible M).power.inversion (law M) p

theorem rate_identity (p : 0 < t) :
    M.radialData.X t = t/7 * ∫ m, (∫ E in Ioi m, (√(E^2-m^2))^7*exp (-t*E)) ∂(masses M) :=
  (admissible M).power.shell_slope (law M) p

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.inner_finite
#print axioms WilsonPublicCheck.Energy.outer_finite
#print axioms WilsonPublicCheck.Energy.inversion
#print axioms WilsonPublicCheck.Energy.rate_identity
