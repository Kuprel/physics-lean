import CheckOnePair
import CheckSingleScaleValues

/-!
# A single pair of Wilson wall predictors

Use one spatial displacement and allow the excess over half the score
to shrink with time. For unit physical displacement a fixed positive
multiple of the inverse square root of time suffices.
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
variable {i : Axis} {n d : ℕ} {c α : ℝ}

theorem raw_pair_finite (a : i ∈ side timeAxis) (p : 0 < c) (e : c ≤ 1) (n d : ℕ) :
    ∀ᶠ b in latticeLimit, M.rawPairTrial a c n d b →
      M.rawReading b n i (2*d) ≤ (4-4*c^2)*M.rawReading b n i d := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [M.single_visible n] with b w
  have k := M.raw_formula b a n
  have v : (2:ℝ)*d = ((2*d:ℕ):ℝ) := by push_cast; rfl
  intro r
  unfold rawPairTrial at r
  dsimp only at r
  rw [k] at r
  rw [v,k,k,M.grid_twice]
  exact paired_loss M.run.family.haar _ (even_period M.data.trajectory _ _)
    (M.gridStep b a d) w p e r

theorem raw_pair_ceiling (a : i ∈ side timeAxis) (v : 0 < d) (p : 0 < c) (e : c ≤ 1)
    (h : ∃ᶠ b in latticeLimit, M.rawPairTrial a c n d b) :
    c^2 ≤ 3*((d:ℝ)^2/stamp n)*(M.bendRate (stamp n) + 1/stamp n) := by
  have k := M.raw_scale a v (q:=4-4*c^2) (by nlinarith)
    ((h.and_eventually (M.raw_pair_finite a p e n d)).mono fun _ x => x.2 x.1)
  linarith only [k]

theorem scale_of_one_pair (h : M.OnePair α) : M.OneScale (4*α) := by
  refine h.mono ?_
  rintro n ⟨i,a,d,v,c,p,e,u,k⟩
  exact ⟨i,a,d,v,4-4*c^2,by nlinarith,by linarith only [u],
    (k.and_eventually (M.raw_pair_finite a p e n d)).mono fun _ x => x.2 x.1⟩

theorem rate_of_one_pair (h : M.OnePair α) : α/3 ≤ M.energyRate := by
  linarith only [M.rate_of_one_scale (M.scale_of_one_pair h)]

theorem gap_of_one_pair (p : 0 < α) (h : M.OnePair α) :
    0 < α/24000000 ∧ Disjoint M.spectrum (Ioo 0 (α/24000000)) := by
  have k := M.gap_of_one_scale (by positivity) (M.scale_of_one_pair h)
  rwa [show 4*α/12/8000000 = α/24000000 by ring] at k

end MatchedModel

theorem matched_of_one_pair
    (h : ∀ G, ∃ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧ M.OnePair α) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,α,p,q⟩ := h G
  exact ⟨M,_,M.gap_of_one_pair p q⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.raw_pair_ceiling

#print axioms WilsonPublicCheck.matched_of_one_pair
