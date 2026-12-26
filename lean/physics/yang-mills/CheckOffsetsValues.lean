import CheckOffsets
import CheckWidthValues

/-!
# The spatial test in actual finite volumes

Separate space and time before rounding, then take exactly the
ordered cutoff and volume limits of the matching construction.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Mirror WilsonAxes WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

variable {z : Spacetime}

theorem lossReading_limit (n : ℕ) (s : ℝ) :
    Tendsto (fun b => M.lossReading b n s) latticeLimit (𝓝 (M.spatialLoss n s)) := by
  unfold spatialLoss transverse lossReading
  apply tendsto_finsetSum
  intro i h
  have t (r : ℝ) : Tendsto (fun b => M.lateral b n i r) latticeLimit
      (𝓝 (across timeAxis i (WilsonLaplace.increment timeAxis M.data.density) (stamp n) r)) := by
    simp only [lateral,dite_eq_left h]
    exact M.response_limit n _
  have e : across timeAxis i (WilsonLaplace.increment timeAxis M.data.density) (stamp n) 0 =
      M.level n := by
    rw [across,zero_smul,add_zero,← M.level_eq]
    exact increment_system M.data.density_balance M.data.density_positive M.data.density_anti
      M.density_limit (fun _ p => M.density_above p) (stamp n)
  have u : Tendsto (fun b => M.reading b n) latticeLimit (𝓝 (M.level n)) := M.reading_limit n
  rw [WilsonLaplace.loss,e,show ∀ x y z : ℝ, 2*x-y-z = (x-y)+(x-z) by intros; ring]
  exact (u.sub (t s)).add (u.sub (t (-s)))

theorem lossReading_bounds :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b → ∀ s,
      0 ≤ M.lossReading b n s ∧ M.lossReading b n s ≤ 12 * M.reading b n := by
  filter_upwards [M.response_max] with b j
  intro n h s
  have v (i : Axis) (e : i ∈ side timeAxis) (z : ℝ) :
      |M.lateral b n i z| ≤ M.reading b n := by
    rw [lateral,dite_eq_left e]
    exact (j n h).2 _
  constructor
  · exact Finset.sum_nonneg fun i e => add_nonneg
      (sub_nonneg.mpr (abs_le.mp (v i e s)).2) (sub_nonneg.mpr (abs_le.mp (v i e (-s))).2)
  have t : 12 * M.reading b n = ∑ _i ∈ side timeAxis, 4*M.reading b n := by
    rw [Finset.sum_const,card_side,nsmul_eq_mul]
    push_cast
    ring
  rw [t]
  refine Finset.sum_le_sum fun i e => ?_
  linarith only [(abs_le.mp (v i e s)).1,(abs_le.mp (v i e (-s))).1]

theorem spatial_iff : M.SpatialTest ↔ 0 < M.energyRate := by
  rw [M.width_iff]
  constructor
  · rintro ⟨c,p,h⟩
    refine ⟨c,p,h.mono fun n u => ?_⟩
    exact le_of_tendsto_of_tendsto_of_frequently ((M.reading_limit n).const_mul c)
      ((M.lossReading_limit n 1).const_mul (stamp n)) u
  rintro ⟨c,p,h⟩
  refine ⟨c/2,half_pos p,h.mono fun n u => ?_⟩
  exact (((M.reading_limit n).const_mul _).eventually_lt
    ((M.lossReading_limit n 1).const_mul _) ((mul_lt_mul_of_pos_right
      (half_lt_self p) (M.level_pos n)).trans_le u)).frequently.mono fun _ e => e.le

theorem spatial_gap (j : M.SpatialTest) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have h := M.spatial_iff.mp j
  exact ⟨_,by positivity,M.gap_of_energyRate h⟩

theorem lossless_of_no_gap (e : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit, stamp n * M.lossReading b n 1 < ε * M.reading b n := by
  have j := mt M.spatial_gap e
  unfold SpatialTest at j
  push Not at j
  exact j ε h

end MatchedModel

theorem matched_of_spatial (h : ∀ G, ∃ M : MatchedModel G, M.SpatialTest) : MatchedGap :=
  matched_gap_iff.mpr fun G => by
    obtain ⟨M,e⟩ := h G
    exact ⟨M,M.spatial_gap e⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.lossReading_limit
#print axioms WilsonPublicCheck.MatchedModel.lossReading_bounds
#print axioms WilsonPublicCheck.MatchedModel.spatial_iff
#print axioms WilsonPublicCheck.MatchedModel.lossless_of_no_gap
#print axioms WilsonPublicCheck.matched_of_spatial
