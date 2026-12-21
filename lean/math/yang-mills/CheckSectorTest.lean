import CheckOnePair
import CheckSectorScore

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

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable (σ : Equiv.Perm Axis)

def peak (T : ℕ) (f j : C(Configuration g l,ℂ)) :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : Site l => sectorScore ν β σ z T f j)

theorem peak_iff {S c : ℝ} (f j : C(Configuration g l,ℂ)) :
    Fits ν β σ T f j S c ↔ (1+2*c)*S ≤ 2*peak ν β σ T f j := by
  rw [fits_iff]
  constructor
  · rintro ⟨z,e⟩
    exact e.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun x => sectorScore ν β σ x T f j) (Finset.mem_univ z)) (by norm_num))
  intro h
  obtain ⟨z,_,w⟩ := Finset.exists_max_image Finset.univ
    (fun x => sectorScore ν β σ x T f j) Finset.univ_nonempty
  exact ⟨z,h.trans (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ w) (by norm_num))⟩

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {c α : ℝ}

def peakScore (a : i ∈ side timeAxis) (n d : ℕ) (b : ℕ × ℕ) : ℝ := by
  have := M.run.family.probability
  let C := M.run.family
  let m := M.data.periods b.1
  let f := M.singleInsertion b n
  let z := M.gridStep b a d
  exact peak C.haar (C.beta b.2 m) (Equiv.swap timeAxis i) (half C b.2 m)
    (f - moved f z) (moved f (twiceOffset z) - moved f z)

theorem peak_trial (a : i ∈ side timeAxis) (n d : ℕ) (b : ℕ × ℕ) (c : ℝ) :
    M.rawPairTrial a c n d b ↔ (1+2*c)*M.rawReading b n i d ≤ M.peakScore a n d b := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  unfold rawPairTrial peakScore
  dsimp only
  rw [peak_iff]
  constructor <;> intro h <;> linarith only [h]

/-- One physical step. The benchmark is half the best unrestricted
score. Only the excess scaled by the square root of time is fixed. -/
def SectorTest (a : i ∈ side timeAxis) (c : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
    (1+2*(c/Real.sqrt (stamp n)))*M.rawReading b n i 1 ≤ M.peakScore a n 1 b

theorem one_pair_of_sector (a : i ∈ side timeAxis) (p : 0 < c) (h : M.SectorTest a c) :
    M.OnePair (c^2) := by
  apply M.unit_pair a p
  exact h.mono fun n v => v.mono fun b w =>
    (M.peak_trial a n 1 b _).mpr (by simpa only [Nat.cast_one] using w)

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

#print axioms WilsonPublicCheck.MatchedModel.peak_trial
#print axioms WilsonPublicCheck.MatchedModel.sector_ceiling
#print axioms WilsonPublicCheck.matched_of_sector
