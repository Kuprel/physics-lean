import checks.CheckEnergyThreshold
import math.EnergyLeading

/-!
# Two natural reference sizes for wall detectors

Using the full mass reading gives a positive comparison as soon as
the energy rate is positive. Using only the exponential at the first
mass requires positive weight there as well.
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

theorem finite_point (x : ℝ) : masses M {x} < ⊤ := by
  have v := ((represents M).finite _ zero_lt_one).measure_ge_lt_top (exp_pos (-1*x))
  refine lt_of_le_of_lt (measure_mono ?_) v
  intro y hy
  have e : y = x := hy
  subst y
  exact le_refl (exp (-1*x))

theorem coefficient_pos : 0 < coefficient M ↔
    0 < M.energyRate ∧ 0 < masses M {M.energyRate} := by
  have eq : coefficient M = amplitude M.energyRate * (masses M).real {M.energyRate} := by
    unfold coefficient amplitude
    ring
  rw [eq]
  constructor
  · intro u
    have h := M.energyRate_nonneg.lt_of_ne fun e => by
      rw [amplitude,← e] at u
      norm_num at u
    have j := pos_of_mul_pos_right u (amplitude_pos h).le
    exact ⟨h,(ENNReal.toReal_pos_iff.mp j).1⟩
  rintro ⟨h,p⟩
  exact mul_pos (amplitude_pos h) (ENNReal.toReal_pos p.ne' (finite_point M _).ne)

def size (R : ℝ → ℝ) (t : ℝ) := R t / (t^3*√t)

def firstMass (t : ℝ) := exp (-M.energyRate*t)

structure Scale (R : ℝ → ℝ) (c : ℝ) : Prop where
  pos : ∀ t, 1 ≤ t → 0 < R t
  lim : Tendsto (fun t => M.excess t / size R t) atTop (𝓝 c)

theorem full_scale : Scale M (energyReading M) (amplitude M.energyRate) := by
  refine ⟨fun _ p => (admissible M).reading_pos p,?_⟩
  apply (admissible M).asymptotic.congr'
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [M.radial_excess p,size]
  change _ = M.excess t / (RadialEnergy.reading M.radialData t / (t^3*√t))
  rw [div_div_eq_mul_div,mul_comm (M.excess t)]

theorem mass_scale : Scale M (firstMass M) (coefficient M) := by
  refine ⟨fun _ _ => exp_pos _,(residue M).congr fun t => ?_⟩
  rw [size,firstMass,neg_mul,exp_neg,div_div_eq_mul_div,div_inv_eq_mul]
  ring

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.finite_point
#print axioms WilsonPublicCheck.Energy.coefficient_pos
#print axioms WilsonPublicCheck.Energy.size
#print axioms WilsonPublicCheck.Energy.firstMass
#print axioms WilsonPublicCheck.Energy.Scale
#print axioms WilsonPublicCheck.Energy.full_scale
#print axioms WilsonPublicCheck.Energy.mass_scale
