import CheckPower
import math.WilsonMass

/-!
# Strict excess at every finite separation
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def plateau := M.energy_power.choose

def excess (r : ℝ) := M.energyPair r - M.plateau

theorem plateau_nonneg : 0 ≤ M.plateau := M.energy_power.choose_spec.1

theorem plateau_limit : Tendsto M.energyPair atTop (𝓝 M.plateau) :=
  M.energy_power.choose_spec.2.1

theorem excess_nonneg (p : 0 < r) : 0 ≤ M.excess r :=
  (M.energy_power.choose_spec.2.2 r r p le_rfl).1

theorem energy_anti : AntitoneOn M.energyPair (Ioi 0) := M.data.axis_anti _

theorem excess_anti : AntitoneOn M.excess (Ioi 0) :=
  fun _ p _ q a => sub_le_sub (M.energy_anti p q a) le_rfl

theorem fast_of_exp (C : ℝ) (p : 0 ≤ C)
    (h : ∀ r, 1 ≤ r → M.excess r ≤ C * exp (-α*r)) :
    M.data.Fast α M.data.energy := by
  refine ⟨C+1,by positivity,?_⟩
  intro t s ht hs
  change M.energyPair _ - M.energyPair _ ≤ _
  have a : M.plateau ≤ M.energyPair (2*t+s) :=
    sub_nonneg.mp (M.excess_nonneg (by linarith))
  apply (sub_le_sub_left a _).trans
  apply (h _ (by linarith : 1 ≤ 2*t)).trans
  rw [mul_pow,sq (exp _),← exp_add,show -α*t + -α*t = -α*(2*t) by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

theorem flat_fast (p : 0 < r) (h : M.excess r = 0) (a : 0 < α) :
    M.data.Fast α M.data.energy := by
  have z := M.excess_nonneg zero_lt_one
  refine M.fast_of_exp (M.excess 1 * exp (α*r)) (by positivity) ?_
  intro t b
  have q := zero_lt_one.trans_le b
  rcases le_total r t with u|u
  · apply (M.excess_anti p q u).trans
    rw [h]
    positivity
  apply (M.excess_anti (show (0:ℝ) < 1 by norm_num) q b).trans
  rw [mul_assoc,← exp_add]
  apply le_mul_of_one_le_right z
  apply one_le_exp
  nlinarith

theorem density_limit :
    Tendsto (WilsonLaplace.value timeAxis M.data.density) atTop (𝓝 M.plateau) :=
  M.plateau_limit.congr' ((eventually_gt_atTop 0).mono fun _ p => (M.data.density_axis p).symm)

theorem radial_excess (p : 0 < r) : M.radialData.Y r = M.excess r := by
  change WilsonLaplace.value timeAxis M.data.density r - _ = _
  rw [M.data.density_axis p]
  rfl

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.radial_excess
