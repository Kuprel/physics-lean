import checks.CheckEnergyReadingLaw
import CheckMassRate
import math.EnergyEdge
import physics.EnergyScalar

/-!
# The fitted mass edge for every matched energy correlation

The measure is determined by the full spatial readings. Its minimum
support point is exactly the energy rate of this refinement. A lower
bound on the support therefore transfers to its Hamiltonian.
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

def masses : Measure ℝ := (reading_measure M).choose

theorem represents : LaplaceTests.Represents (energyReading M) (masses M) :=
  (reading_measure M).choose_spec

theorem unique {ν : Measure ℝ} (h : LaplaceTests.Represents (energyReading M) ν) :
    ν = masses M :=
  (admissible M).unique.unique h (represents M)

theorem law : MassUV.Law (scalar M.radialData) (masses M) :=
  (admissible M).power.law (represents M)

theorem least : IsLeast (masses M).support M.energyRate :=
  (admissible M).power.least (law M)

theorem threshold {m : ℝ} : masses M (Iio m) = 0 ↔ m ≤ M.energyRate :=
  (admissible M).power.edge (law M)

theorem gap {m : ℝ} (p : 0 < m) (a : masses M (Iio m) = 0) :
    Disjoint M.spectrum (Ioo 0 (m/8000000)) :=
  M.data.energy_gap p ((M.fast_iff p).mpr ((threshold M).mp a))

def coefficient :=
  15*M.energyRate^2 * ((masses M).real {M.energyRate} * MassProfile.profile M.energyRate 0)

theorem residue : Tendsto (fun t => exp (M.energyRate*t) * (t^3*√t) * M.excess t)
    atTop (𝓝 (coefficient M)) := by
  have d := (admissible M).power
  apply (d.residue (law M) (d.support (law M))).congr'
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [envelope,M.radial_excess p]
  rfl

theorem tail_upper {C : ℝ} (h : coefficient M < C) :
    ∀ᶠ t in atTop, exp (M.energyRate*t) * (t^3*√t) * M.excess t ≤ C :=
  (residue M).eventually_le_const h

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.masses
#print axioms WilsonPublicCheck.Energy.represents
#print axioms WilsonPublicCheck.Energy.unique
#print axioms WilsonPublicCheck.Energy.law
#print axioms WilsonPublicCheck.Energy.least
#print axioms WilsonPublicCheck.Energy.threshold
#print axioms WilsonPublicCheck.Energy.gap
#print axioms WilsonPublicCheck.Energy.coefficient
#print axioms WilsonPublicCheck.Energy.residue
#print axioms WilsonPublicCheck.Energy.tail_upper
