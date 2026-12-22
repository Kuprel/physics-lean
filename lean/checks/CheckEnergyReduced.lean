import checks.CheckEnergyGrowth
import physics.DampedClass

/-!
# Spectral data of the rescaled Wilson energy

The closed support is the full upper half-line. On Lebesgue-null
sets all positive masses retain their original weights times an
explicit positive multiplier. This measure is auxiliary.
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

open DampedRadial Real
variable {t a : ℝ} {B : Set ℝ}

def transformed (t : ℝ) := t^3*√t*M.excess t

def auxiliary := (masses M).bind family

theorem transformed_eq (p : 0 < t) : transformed M t = reduced M.radialData t := by
  rw [transformed,← M.radial_excess p,reduced,factor]

theorem auxiliary_law : LaplaceTests.Represents (reduced M.radialData) (auxiliary M) :=
  bind_representation (admissible M).power (law M)

theorem transform_law : LaplaceTests.Represents (transformed M) (auxiliary M) :=
  ⟨(auxiliary_law M).support,(auxiliary_law M).finite,fun _ p =>
    (transformed_eq M p).trans ((auxiliary_law M).value _ p)⟩

theorem samples_unique {F : ℝ → ℝ} {ν : Measure ℝ} (r : LaplaceTests.Represents F ν)
    (e : ∀ n : ℕ, F (n+1:ℝ) = transformed M (n+1:ℝ)) :
    ν = auxiliary M := LaplaceTests.discrete_unique r (transform_law M) e

theorem auxiliary_support : (auxiliary M).support = Ici M.energyRate :=
  full_support (admissible M).power (law M) (auxiliary_law M)

theorem null_sets (s : MeasurableSet B) :
    auxiliary M B = 0 ↔ volume (B ∩ Ioi M.energyRate) = 0 ∧ masses M (B ∩ Ioi 0) = 0 :=
  DampedRadial.null_iff (admissible M).power (law M) (auxiliary_law M) s

theorem singular_weights (s : MeasurableSet B) (h : volume B = 0) :
    auxiliary M B = ∫⁻ x in B, ENNReal.ofReal (RadialEnergy.amplitude x) ∂masses M :=
  (singular (admissible M).power (law M) (auxiliary_law M) s h).trans (withDensity_apply _ s)

theorem atom_weights (x : ℝ) :
    (auxiliary M).real {x} = RadialEnergy.amplitude x * (masses M).real {x} :=
  singleton_real (admissible M).power (law M) (auxiliary_law M) x

theorem atom_test (p : 0 < a) :
    0 < auxiliary M {a} ↔ 0 < masses M {a} := by
  rw [singletons (admissible M).power (law M) (auxiliary_law M),
    ENNReal.mul_pos_iff, and_iff_right (ENNReal.ofReal_pos.mpr (amplitude_pos p))]

theorem no_zero_atom : auxiliary M {0} = 0 := by
  rw [singletons (admissible M).power (law M) (auxiliary_law M)]
  simp [RadialEnergy.amplitude]

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.transformed
#print axioms WilsonPublicCheck.Energy.auxiliary
#print axioms WilsonPublicCheck.Energy.transformed_eq
#print axioms WilsonPublicCheck.Energy.auxiliary_law
#print axioms WilsonPublicCheck.Energy.transform_law
#print axioms WilsonPublicCheck.Energy.samples_unique
#print axioms WilsonPublicCheck.Energy.auxiliary_support
#print axioms WilsonPublicCheck.Energy.null_sets
#print axioms WilsonPublicCheck.Energy.singular_weights
#print axioms WilsonPublicCheck.Energy.atom_weights
#print axioms WilsonPublicCheck.Energy.atom_test
#print axioms WilsonPublicCheck.Energy.no_zero_atom
