import CheckThreeReadings
import math.WilsonSpatialFloor
import CheckThreeReadingsValues

/-!
# An unconditional floor for the three spatial readings

After rescaling by the running dimensionless ratio K/Q, the leading
constant remains 27/5 even at zero mass. Nonnegativity of the radial
Laplacian gives K/Q at least eight.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonInvariant WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {s : ℕ → ℝ} {c : ℝ}

def runningIndex (n : ℕ) := M.radialData.widthIndex (stamp n)

theorem index_floor (n : ℕ) : 8 ≤ M.runningIndex n :=
  M.radialData.width_eight M.second_strict M.bendRate_anti (stamp_pos n)

theorem relative_readings (a : i ∈ side timeAxis) (v : ∀ᶠ n in atTop, 0 < s n)
    (u : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 0)) :
    Tendsto (fun x => stamp x.1 * M.boxDefect i s x / M.runningIndex x.1)
      lateBoxes (𝓝 (27/5)) := by
  have z := M.raw_positive a v u
  have f (n : ℕ) (p : 0 < s n) (j : 0 < M.rawLoss i n (s n)) :
      Tendsto (fun b => stamp n * M.boxDefect i s (n,b) / M.runningIndex n) latticeLimit
        (𝓝 (stamp n * M.radialData.doublingDefect (stamp n) (s n) / M.runningIndex n)) := by
    rw [doublingDefect,← M.raw_radial a,← M.raw_radial a]
    have y := M.raw_limit a n (s n)
    exact ((((y.const_mul 4).sub (M.raw_limit a n (2*s n))).const_mul (stamp n)).div
      (y.const_mul (s n ^ 2)) (mul_pos (sq_pos_of_pos p) j).ne').const_mul (stamp n)
      |>.div_const _
  have k := M.radialData.relative_defect M.second_strict M.bendRate_anti
    (fun _ p => M.bendRate_lower p) M.energyRate_nonneg stamp_limit M.bendRate_limit v u
  apply tendsto_order.mpr
  constructor
  · intro x y
    apply eventually_curry_iff.mpr
    filter_upwards [v,z,k.eventually (lt_mem_nhds y)] with n p j w
    exact (f n p j).eventually (lt_mem_nhds w)
  intro x y
  apply eventually_curry_iff.mpr
  filter_upwards [v,z,k.eventually (gt_mem_nhds y)] with n p j w
  exact (f n p j).eventually (gt_mem_nhds w)

theorem relative_unit (a : i ∈ side timeAxis) :
    Tendsto (fun x => stamp x.1 ^ 2 * M.unitBend i x / (M.unitLoss i x * M.runningIndex x.1))
      lateBoxes (𝓝 (27/5)) := by
  apply (M.relative_readings a (s:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)).congr
  intro x
  simp only [boxDefect,unitBend,unitLoss,one_pow,one_mul,mul_one,← mul_div_assoc]
  ring

theorem three_floor (a : i ∈ side timeAxis) (p : 0 ≤ c) (h : c < 216/5) :
    ∀ᶠ x in lateBoxes, c*M.unitLoss i x < stamp x.1 ^ 2 * M.unitBend i x := by
  have v : c/8 < 27/5 := by linarith only [h]
  filter_upwards [M.unitLoss_pos a,(M.relative_unit a).eventually (lt_mem_nhds v)] with x u w
  have e := M.index_floor x.1
  have q : 0 < M.runningIndex x.1 := by linarith only [e]
  have j := (lt_div_iff₀ (mul_pos u q)).mp w
  linarith only [j,mul_le_mul_of_nonneg_left e (mul_nonneg p u.le)]

theorem bend_positive (a : i ∈ side timeAxis) :
    ∀ᶠ x in lateBoxes, 0 < M.unitBend i x := by
  filter_upwards [M.three_floor a (c:=0) le_rfl (by norm_num)] with x b
  rw [zero_mul] at b
  exact pos_of_mul_pos_right b (sq_nonneg _)

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.relative_readings
#print axioms WilsonPublicCheck.MatchedModel.three_floor
