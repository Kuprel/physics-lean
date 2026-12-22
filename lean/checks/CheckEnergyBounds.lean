import checks.CheckEnergyShellLaw
import CheckStrictMassValues
import physics.EnergyFields
import math.RadialShellQuotient

/-!
# The effective mass and sharp bounds for the original matched model

The ratios of individual mass kernels bracket the ratio of the
energy excess at two positive times. The estimate at zero mass
includes an exact limit in terms of the atom there.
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
variable {t s : ℝ}

theorem excess_zero : Tendsto M.radialData.Y atTop (𝓝 0) :=
  (admissible M).power.decay.zero (by decide)

theorem mass_mean (p : 0 < t) :
    M.effectiveMass t^2 = (∫ m, m^2*RadialShell.kernel 2 t m ∂masses M) / M.excess t := by
  rw [inversion M p]
  exact (admissible M).power.effective (law M) p

theorem mass_fourth (p : 0 < t) :
    M.radialData.Z t = ∫ m, m^4*RadialShell.kernel 2 t m ∂masses M :=
  (admissible M).power.double_lap (law M) p

theorem bounds (p : 0 < s) (q : s ≤ t) :
    RadialShell.kernel 2 t (M.effectiveMass s)/RadialShell.kernel 2 s (M.effectiveMass s)
      ≤ M.excess t/M.excess s ∧ M.excess t/M.excess s ≤
    RadialShell.kernel 2 t M.energyRate/RadialShell.kernel 2 s M.energyRate := by
  rw [← M.radial_excess (p.trans_le q),← M.radial_excess p]
  exact RadialShell.ratio_bounds (excess_zero M) p q

theorem single_atom {a : ℝ} (v : 0 ≤ a) (h : a ≤ M.energyRate) :
    Tendsto (fun t => M.excess t / RadialShell.kernel 2 t a) atTop
      (𝓝 ((masses M).real {a})) := by
  apply (RadialShell.residue (law M) v ((threshold M).mpr h)).congr'
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [← M.radial_excess p,← (admissible M).power.inversion (law M) p]

theorem zero_weight :
    Tendsto (fun t => t^6*M.excess t) atTop (𝓝 (120*(masses M).real {0})) := by
  apply ((single_atom M le_rfl M.energyRate_nonneg).const_mul 120).congr'
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [RadialShell.massless _ p,div_div_eq_mul_div]
  norm_num [Nat.factorial]
  ring

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.excess_zero
#print axioms WilsonPublicCheck.Energy.mass_mean
#print axioms WilsonPublicCheck.Energy.mass_fourth
#print axioms WilsonPublicCheck.Energy.bounds
#print axioms WilsonPublicCheck.Energy.single_atom
#print axioms WilsonPublicCheck.Energy.zero_weight
