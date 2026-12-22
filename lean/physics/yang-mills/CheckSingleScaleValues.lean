import CheckSingleScale
import CheckPairedWallsValues

/-!
# Detecting a positive energy rate at one spatial separation

Use a single energy insertion, without a time difference. Taking a
spatial difference cancels its constant part. A fractional improvement
in the doubling bound of order d²/t suffices at just one distance d
on each of arbitrarily late time slices.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace SideMirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {q c α : ℝ}

theorem single_visible (n : ℕ) :
    ∀ᶠ b in latticeLimit, ∀ U V, EqOn U V
      (front _ (half M.run.family b.2 (M.data.periods b.1))) →
      M.singleInsertion b n U = M.singleInsertion b n V := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop n)] with b x y
  unfold room at y
  exact front_visible x n (by omega)

theorem raw_scale (a : i ∈ side timeAxis) (p : 0 < d) (u : 0 ≤ q)
    (w : ∃ᶠ b in latticeLimit, M.rawReading b n i (2*d) ≤ q * M.rawReading b n i d) :
    4-q ≤ 12*((d:ℝ)^2/stamp n)*(M.bendRate (stamp n) + 1/stamp n) := by
  have e := le_of_tendsto_of_tendsto_of_frequently (M.raw_limit a n (2*d))
    ((M.raw_limit a n d).const_mul q) w
  exact Quartic.single_scale M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ h => M.density_above h) M.covariant_density
    a M.second_strict M.bendRate_anti (stamp_pos n) (by positivity) u e

theorem rate_of_one_scale (h : M.OneScale α) : α/12 ≤ M.energyRate := by
  have k := M.bendRate_limit.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop stamp_limit)
  rw [add_zero] at k
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds k
  refine h.mono ?_
  rintro n ⟨i,a,d,p,q,u,v,w⟩
  have j := v.trans (M.raw_scale a p u w)
  have t := stamp_pos n
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 / stamp n by positivity)
  linarith only [j]

theorem gap_of_one_scale (p : 0 < α) (h : M.OneScale α) :
    0 < α/12/8000000 ∧ Disjoint M.spectrum (Ioo 0 (α/12/8000000)) := by
  have z : 0 < α/12 := by positivity
  exact ⟨by positivity,M.data.energy_gap z ((M.fast_iff z).mpr (M.rate_of_one_scale h))⟩

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.raw_scale
#print axioms WilsonPublicCheck.MatchedModel.gap_of_one_scale
