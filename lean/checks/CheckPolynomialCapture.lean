import checks.CheckWallPolynomial
import checks.CheckWallFrontier

/-!
# An equivalent criterion for U24 with finite expressions only

The detector can depend on the box, as can its degree and coefficients.
All constants in its polynomial expression have rational real and imaginary
parts. The width and fraction constants are uniform in the late-box filter.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def polySlab (D ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D * stamp x.1 ∧
    ∃ y p, ε*(2*M.unitLoss i.val x) < polyScore C.haar (C.beta b.2 m) F (w*R) σ y T p

variable {D ε : ℝ} {x : Box}

theorem to_poly (p : 0 < ε) (v : 0 < M.unitLoss i.val x)
    (h : M.captured i.property D ε x) : M.polySlab i D (ε/2) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨w,b,k,y,e⟩ := h
  refine ⟨w,b,k,y,(polyScore_iff _ _ _ _ _ _ _ _).mp ?_⟩
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self p)
    (mul_pos (by norm_num) v)) e

theorem of_poly (h : M.polySlab i D ε x) : M.captured i.property D ε x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨w,b,k,y,p,e⟩ := h
  exact ⟨w,b,k,y,((polyScore_iff _ _ _ _ _ _ _ _).mpr ⟨p,e⟩).le⟩

end MatchedModel

theorem polynomial_capture_iff : WilsonLocalization ↔
    ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
      ∃ᶠ x in late, M.polySlab i D ε x := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,q⟩ := h G
    refine ⟨M,i,D,ε/2,d,half_pos p,?_⟩
    have a := (M.late_capture i D ε).mp q
    exact (a.and_eventually (M.unitLoss_pos i.property)).mono
      fun _ x => M.to_poly i p x.2 x.1
  intro h G
  obtain ⟨M,i,D,ε,d,p,q⟩ := h G
  exact ⟨M,i,D,ε,d,p,(M.late_capture i D ε).mpr (q.mono fun _ h => M.of_poly i h)⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.polySlab
#print axioms WilsonPublicCheck.MatchedModel.to_poly
#print axioms WilsonPublicCheck.MatchedModel.of_poly
#print axioms WilsonPublicCheck.polynomial_capture_iff
