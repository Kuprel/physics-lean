import checks.CheckSlabApplied
import checks.CheckSlabScales
import physics.SlabPassage
import math.CreutzLimit

/-!
# A strict violation along the ordered Wilson limits

For each fixed spatial scale, the continuum values are taken before
the limit in time. Strict violation at a sufficiently large scale
therefore holds on whole tails of boxes in the required order.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror UnsolvedTargets.Infrared SlabDifference SlabReflection
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

theorem profile_limit {k : ℕ} (p : 0 < k) (j : ℕ) :
    Tendsto (fun x => M.boxProfile i k x j / M.radialData.Y (stamp x.1))
      lateBoxes (𝓝 (profile (scale k M.energyRate) j)) := by
  let r := fun n (d : ℕ) => M.rawLoss i.val n d
  have t := SlabDifference.samples_limit (Y:=fun n => M.radialData.Y (stamp n)) (u:=r)
    (m:=M.energyRate) stamp_limit (fun h => M.spatial_ratio i h) p j
  refine Theory.Creutz.iterated (m:=latticeLimit)
    (f:=fun n b => M.boxProfile i k (n,b) j / M.radialData.Y (stamp n)) ?_ t
  filter_upwards with n
  let L := spanAt k (stamp n)
  let d := SlabDifference.separation L j
  exact (((M.raw_limit i.property n ((d-(L+1):ℕ):ℝ)).add
    (M.raw_limit i.property n ((d+(L+1):ℕ):ℝ))).sub
      ((M.raw_limit i.property n d).const_mul 2)).div_const _

theorem signal_size (k : ℕ) :
    Tendsto (fun x : Box => ((spanAt k (stamp x.1)+1:ℕ):ℝ)^2*(2*M.unitLoss i.val x) /
      M.radialData.Y (stamp x.1)) lateBoxes (𝓝 (7/3*scale k M.energyRate)) := by
  have s := signal_limit (Y:=fun n => M.radialData.Y (stamp n))
    (V:=fun n => M.rawLoss i.val n 1) stamp_limit stamp_pos (M.unit_ratio i) k
  refine Theory.Creutz.iterated (m:=latticeLimit)
    (f:=fun n b => ((spanAt k (stamp n)+1:ℕ):ℝ)^2*(2*M.unitLoss i.val (n,b)) /
      M.radialData.Y (stamp n)) ?_ s
  filter_upwards with n
  exact (((M.raw_limit i.property n 1).const_mul 2).const_mul _).div_const _

theorem eventual_excess {k : ℕ} (p : 0 < k) (b : start ≤ scale k M.energyRate) :
    ∀ᶠ x in lateBoxes, 25*(((spanAt k (stamp x.1)+1:ℕ):ℝ)^2*(2*M.unitLoss i.val x)) <
      diff (2*SlabDifference.order (scale k M.energyRate)) (M.boxProfile i k x) 0 :=
  strict_excess (u:=M.boxProfile i k) (Y:=fun x => M.radialData.Y (stamp x.1))
    (V:=fun x => ((spanAt k (stamp x.1)+1:ℕ):ℝ)^2*(2*M.unitLoss i.val x)) b
    (fun x => M.radialData.pos _ (stamp_pos x.1)) (M.profile_limit i p) (M.signal_size i k)

theorem loses_signal {D : ℝ} (d : 0 < D) (m : 0 < M.energyRate) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ x in lateBoxes, ¬ M.unrestricted i D ε x := by
  obtain ⟨k,c,b⟩ := choose_scale m ⌈Real.sqrt D⌉₊
  have p := lt_of_lt_of_le (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr d)) c
  let n := SlabDifference.order (scale k M.energyRate)
  refine ⟨_,(allowance n).1,(allowance n).2,?_⟩
  filter_upwards [M.eventual_excess i p b,M.profile_bound i d c n] with x a t
  exact fun u => (not_lt_of_ge ((le_abs_self _).trans (t u))) a

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.profile_limit
#print axioms WilsonPublicCheck.MatchedModel.signal_size
#print axioms WilsonPublicCheck.MatchedModel.eventual_excess
#print axioms WilsonPublicCheck.MatchedModel.loses_signal
