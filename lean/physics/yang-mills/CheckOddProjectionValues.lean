import CheckOddProjection
import CheckOddTestValues

/-!
# Orthogonal projection to odd wall detectors

The odd part of a target is orthogonal to every even detector.
Taking the odd part cannot increase the squared norm. This allows
conditional averaging on the common supporting links.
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
variable {i : Axis} {N : ℕ} {D ε : ℝ}

theorem odd_of_capture (a : i ∈ side timeAxis) (v : 4 ≤ (N:ℝ)*ε)
    (h : ∃ᶠ x in lateBoxes, M.captured a D ε x) :
    ∃ᶠ x in lateBoxes, M.oddTrial a N D x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  refine (h.and_eventually ((M.block_room N D).and (M.unitLoss_pos a))).mono ?_
  rintro x ⟨⟨w,p,q,y,k⟩,r,b⟩
  let C := M.run.family
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 a 1)
  let m := M.data.periods x.2.1
  obtain ⟨u,j,l,s⟩ := (block_best C.haar (C.beta x.2.2 m) (w*(C.denominator x.2.2).val)
    (Equiv.swap timeAxis i) y (half C x.2.2 m) F).1
  refine ⟨w,p,q,r w q,y,u,j,l,?_⟩
  rw [s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg N))
  linarith only [mul_le_mul_of_nonneg_right v b.le]

theorem capture_gap (a : i ∈ side timeAxis) (q : 0 < D) (p : 0 < ε)
    (h : ∃ᶠ x in lateBoxes, M.captured a D ε x) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint M.spectrum (Ioo 0 δ) := by
  obtain ⟨N,b⟩ := exists_nat_gt (4/ε)
  have v := (div_lt_iff₀ p).mp b
  have u : 0 < N := by
    exact_mod_cast (show 0 < (N:ℝ) from lt_trans (by positivity) b)
  exact ⟨_,M.odd_gap a u q (M.odd_of_capture a v.le h)⟩

theorem capture_vanishes (a : i ∈ side timeAxis) (q : 0 < D) (p : 0 < ε)
    (h : M.energyRate = 0) : ∀ᶠ x in lateBoxes, ¬M.captured a D ε x := by
  by_contra! k
  obtain ⟨N,b⟩ := exists_nat_gt (4/ε)
  have v := (div_lt_iff₀ p).mp b
  have u : 0 < N := by
    exact_mod_cast (show 0 < (N:ℝ) from lt_trans (by positivity) b)
  have j := M.odd_rate a u q (M.odd_of_capture a v.le k)
  rw [h] at j
  exact (by positivity : 0 < 5/(27*(N:ℝ)^3*D)).not_ge j

end MatchedModel
open MatchedModel in
theorem matched_of_capture
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ D ε : ℝ,
      0 < D ∧ 0 < ε ∧ ∃ᶠ x in lateBoxes, M.captured a D ε x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,D,ε,q,p,u⟩ := h G
  exact ⟨M,M.capture_gap a q p u⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.capture_vanishes
#print axioms WilsonPublicCheck.matched_of_capture
