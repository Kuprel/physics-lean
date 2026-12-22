import CheckOddTest
import CheckSpatialFloorValues

/-!
# A positive fraction of the score on a spatial slab suffices

Test the unit spatial energy difference with one wall detector odd
under reflection through the center of its supporting slab. The
fraction captured can be arbitrarily small but fixed. The permitted
slab width grows with the square root of physical time.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {N w n : ℕ} {D : ℝ}

theorem odd_trial_bound (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D) :
    ∀ᶠ x in lateBoxes, M.oddTrial a N D x →
      (1/((N:ℝ)^3*D))*M.unitLoss i x ≤ stamp x.1 * M.unitBend i x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [vis,M.bend_positive a] with x v j
  rintro ⟨w,u,d,r,y,A,b,c,g⟩
  have k := M.raw_formula x.2 a x.1 1
  have t := M.raw_formula x.2 a x.1 (2*1)
  rw [M.grid_twice] at t
  norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at k t
  rw [unitLoss,k] at g
  have f := odd_gradient M.run.family.haar _ (even_period M.data.trajectory _ _) v
    (Equiv.swap timeAxis i) y _ (M.unit_grid _ a) b c p u r g
  have z : M.unitLoss i x ≤ (N:ℝ)^3*(2*(w:ℝ))^2*M.unitBend i x := by
    rw [unitBend,unitLoss,k,t]
    exact f
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [z,mul_le_mul_of_nonneg_right d (mul_pos
    (show 0 < (N:ℝ)^3 by positivity) j).le]

theorem odd_three (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    M.ThreeReadings i (1/((N:ℝ)^3*D)) :=
  (h.and_eventually (M.odd_trial_bound a p q)).mono fun _ u => u.2 u.1

theorem odd_rate (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    5/(27*(N:ℝ)^3*D) ≤ M.energyRate := by
  rw [show 5/(27*(N:ℝ)^3*D) = 5/27*(1/((N:ℝ)^3*D)) by ring]
  linarith only [M.three_bound a (M.odd_three a p q h)]

theorem odd_gap (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    let δ := 1/(43200000*(N:ℝ)^3*D)
    0 < δ ∧ Disjoint M.spectrum (Ioo 0 δ) := by
  have g := M.three_gap a (by positivity) (M.odd_three a p q h)
  rwa [show 1/((N:ℝ)^3*D)/43200000 = 1/(43200000*(N:ℝ)^3*D) by ring] at g

end MatchedModel
open MatchedModel in
theorem matched_of_odd
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ N : ℕ,
      0 < N ∧ ∃ D : ℝ, 0 < D ∧ ∃ᶠ x in lateBoxes, M.oddTrial a N D x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,N,p,D,q,u⟩ := h G
  exact ⟨M,_,M.odd_gap a p q u⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.odd_rate
#print axioms WilsonPublicCheck.matched_of_odd
