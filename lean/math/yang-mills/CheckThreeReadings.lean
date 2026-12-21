import CheckSectorTest
import math.WilsonRemainderRate

/-!
# Recovering the energy rate from one time and three spatial positions

The normalized difference between four times the spatial loss and
the loss at double the displacement has limit 27m/5. Each box uses
only the readings at zero, one and two spatial steps.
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
variable {i : Axis} {s : ℕ → ℝ} {c α : ℝ}

theorem raw_radial (a : i ∈ side timeAxis) (n : ℕ) (v : ℝ) :
    M.rawLoss i n v = M.radialData.Y (stamp n) - M.radialData.response (stamp n) v := by
  have k := Quartic.radial_response M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ p => M.density_above p)
    M.covariant_density a (stamp_pos n) v
  change _ - M.plateau = M.radialData.response (stamp n) v at k
  rw [rawLoss,Quartic.sideChange,← k,M.radial_excess (stamp_pos n),excess]
  rw [sub_sub_sub_cancel_right,energyPair,← M.data.density_axis (stamp_pos n)]
  rfl

theorem raw_positive (a : i ∈ side timeAxis) (v : ∀ᶠ n in atTop, 0 < s n)
    (u : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < M.rawLoss i n (s n) := by
  have j := M.radialData.scaled_side_limit M.second_strict M.bendRate_anti
    (fun _ p => M.bendRate_lower p) M.energyRate_nonneg stamp_limit M.bendRate_limit v u
  filter_upwards [v,j.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 7/6))] with n p e
  have q := stamp_pos n
  have y : 0 < M.radialData.radialQ (stamp n) :=
    div_pos (M.radialData.x_positive M.second_strict M.bendRate_anti q) q
  rw [M.raw_radial a]
  rwa [scaledSide,lt_div_iff₀ (by positivity),zero_mul] at e

def boxDefect (i : Axis) (s : ℕ → ℝ) (x : ℕ × ℕ × ℕ) :=
  let L := M.rawReading x.2 x.1 i
  stamp x.1 * (4*L (s x.1) - L (2*s x.1)) / (s x.1 ^ 2 * L (s x.1))

theorem defect_readings (a : i ∈ side timeAxis) (v : ∀ᶠ n in atTop, 0 < s n)
    (u : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 0)) :
    Tendsto (M.boxDefect i s) lateBoxes (𝓝 (27/5*M.energyRate)) := by
  have z := M.raw_positive a v u
  have f (n : ℕ) (p : 0 < s n) (j : 0 < M.rawLoss i n (s n)) :
      Tendsto (fun b => M.boxDefect i s (n,b)) latticeLimit
        (𝓝 (M.radialData.doublingDefect (stamp n) (s n))) := by
    rw [doublingDefect,← M.raw_radial a,← M.raw_radial a]
    have y := M.raw_limit a n (s n)
    exact (((y.const_mul 4).sub (M.raw_limit a n (2*s n))).const_mul (stamp n)).div
      (y.const_mul (s n ^ 2)) (mul_pos (sq_pos_of_pos p) j).ne'
  have k := M.radialData.defect_limit M.second_strict M.bendRate_anti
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

def unitLoss (i : Axis) (x : ℕ × ℕ × ℕ) := M.rawReading x.2 x.1 i 1
def unitBend (i : Axis) (x : ℕ × ℕ × ℕ) :=
  4*M.unitLoss i x - M.rawReading x.2 x.1 i 2

theorem unitLoss_pos (a : i ∈ side timeAxis) : ∀ᶠ x in lateBoxes, 0 < M.unitLoss i x := by
  apply eventually_curry_iff.mpr
  filter_upwards [M.raw_positive a (s:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)] with n p
  exact (M.raw_limit a n 1).eventually (lt_mem_nhds p)

theorem three_limit (a : i ∈ side timeAxis) :
    Tendsto (fun x => stamp x.1*M.unitBend i x/M.unitLoss i x)
      lateBoxes (𝓝 (27/5*M.energyRate)) := by
  apply (M.defect_readings a (s:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)).congr
  intro x
  simp only [boxDefect,unitBend,unitLoss,one_pow,one_mul,mul_one]

def ThreeReadings (i : Axis) (α : ℝ) : Prop :=
  ∃ᶠ x in lateBoxes, α*M.unitLoss i x ≤ stamp x.1*M.unitBend i x

theorem three_bound (a : i ∈ side timeAxis) (h : M.ThreeReadings i α) :
    α ≤ 27/5*M.energyRate := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.three_limit a)
  exact (h.and_eventually (M.unitLoss_pos a)).mono fun _ u => (le_div_iff₀ u.2).mpr u.1

theorem three_above (a : i ∈ side timeAxis) (h : α < 27/5*M.energyRate) :
    ∀ᶠ x in lateBoxes, α*M.unitLoss i x < stamp x.1*M.unitBend i x := by
  filter_upwards [M.unitLoss_pos a,(M.three_limit a).eventually (lt_mem_nhds h)] with x p b
  exact (lt_div_iff₀ p).mp b

theorem three_iff (a : i ∈ side timeAxis) :
    (∃ α, 0 < α ∧ M.ThreeReadings i α) ↔ 0 < M.energyRate := by
  constructor
  · rintro ⟨α,p,q⟩
    linarith only [M.three_bound a q,p]
  intro h
  exact ⟨M.energyRate,h,((M.three_above a (α:=M.energyRate) (by linarith)).mono
    fun _ v => v.le).frequently⟩

theorem three_gap (a : i ∈ side timeAxis) (p : 0 < α) (h : M.ThreeReadings i α) :
    0 < α/43200000 ∧ Disjoint M.spectrum (Ioo 0 (α/43200000)) := by
  have q : 0 < 5*α/27 := by positivity
  have j := M.data.energy_gap q ((M.fast_iff q).mpr (by linarith only [M.three_bound a h]))
  rw [show 5*α/27/8000000 = α/43200000 by ring] at j
  exact ⟨by positivity,j⟩


theorem sector_implies_three (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    M.ThreeReadings i (4*c^2) := by
  have y := h.and_eventually (stamp_limit.eventually (eventually_ge_atTop (c^2)))
  have z : ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
      4*c^2*M.unitLoss i (n,b) ≤ stamp n*M.unitBend i (n,b) := by
    refine y.mono ?_
    rintro n ⟨v,u⟩
    have t := stamp_pos n
    have j := Real.sqrt_pos.mpr t
    have q := div_pos p j
    have r := (div_le_one j).mpr ((Real.le_sqrt p.le t.le).mpr u)
    refine (v.and_eventually (M.raw_pair_finite a q r n 1)).mono ?_
    rintro b ⟨f,k⟩
    have e := k ((M.peak_trial a n 1 b _).mpr (by simpa only [Nat.cast_one] using f))
    rw [Nat.cast_one,mul_one,div_pow,Real.sq_sqrt t.le] at e
    simp only [unitBend,unitLoss]
    field_simp at e
    linarith only [e]
  intro e
  exact z ((eventually_curry_iff.mp e).mono fun _ b => not_frequently.mpr b)

theorem sector_rate_improved (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    20*c^2/27 ≤ M.energyRate := by
  linarith only [M.three_bound a (M.sector_implies_three a p h)]

theorem sector_gap_improved (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    0 < c^2/10800000 ∧ Disjoint M.spectrum (Ioo 0 (c^2/10800000)) := by
  have q := M.three_gap a (by positivity) (M.sector_implies_three a p h)
  rwa [show 4*c^2/43200000 = c^2/10800000 by ring] at q

end MatchedModel

theorem matched_of_three
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i ∈ side timeAxis, ∃ α : ℝ,
      0 < α ∧ M.ThreeReadings i α) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,α,p,q⟩ := h G
  exact ⟨M,_,M.three_gap a p q⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.defect_readings
#print axioms WilsonPublicCheck.MatchedModel.three_iff
#print axioms WilsonPublicCheck.MatchedModel.sector_gap_improved
#print axioms WilsonPublicCheck.matched_of_three
