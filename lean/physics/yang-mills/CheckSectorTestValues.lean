import CheckSectorTest
import CheckOnePairValues

/-!
# One finite integral test on three energy insertions

The plane position has finitely many choices. The prediction on each
sector is obtained by conditional averaging with the Wilson density.
This test has no quantifiers over detectors.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {c α : ℝ}

theorem sector_rate (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    c^2/3 ≤ M.energyRate :=
  M.rate_of_one_pair (M.one_pair_of_sector a p h)

theorem sector_gap (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    0 < c^2/24000000 ∧ Disjoint M.spectrum (Ioo 0 (c^2/24000000)) :=
  M.gap_of_one_pair (sq_pos_of_pos p) (M.one_pair_of_sector a p h)

theorem sector_ceiling (a : i ∈ side timeAxis) (p : 0 < c) (v : 3*M.energyRate < c^2) :
    ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit,
      M.peakScore a n 1 b < (1+2*(c/Real.sqrt (stamp n)))*M.rawReading b n i 1 := by
  by_contra! h
  linarith only [v,M.sector_rate a p h]

end MatchedModel

theorem matched_of_sector
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ c : ℝ,
      0 < c ∧ M.SectorTest a c) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,c,p,q⟩ := h G
  exact ⟨M,_,M.sector_gap a p q⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.sector_ceiling
#print axioms WilsonPublicCheck.matched_of_sector
