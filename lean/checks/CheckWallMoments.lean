import checks.CheckOddFamily

/-!
# A correlation-only criterion for odd wall capture

Arbitrary finite families are allowed. Squared overlaps are summed
and the largest absolute Gram row sum is charged only once. At any
positive threshold the criterion is exact.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology UnsolvedTargets UnsolvedTargets.Infrared
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {L T : ℕ}
  {σ : Equiv.Perm Axis} {y : Site l} {B : ℝ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (f : C(Configuration g l,ℂ))

def detected (L : ℕ) (σ : Equiv.Perm Axis) (y : Site l) (T : ℕ) (B : ℝ) : Prop :=
  let μ := wilsonLaw g l β ν
  ∃ n : ℕ, ∃ A : Fin n → C(Configuration g l,ℂ),
    (∀ i, OddBlock L (A i)) ∧ (∀ i, OnWalls T (framed σ y A i)) ∧
    ∃ K : ℝ, 0 < K ∧
      (∀ i, ∑ j, |moment μ (framed σ y A i) (framed σ y A j)| ≤ K) ∧
      K*B ≤ ∑ i, (moment μ f (framed σ y A i))^2

theorem scalar {s q B : ℝ} (a : 0 ≤ q) (p : 0 < B) (b : B ≤ 2*s-q) :
    ∃ K : ℝ, 0 < K ∧ |q| ≤ K ∧ K*B ≤ s^2 := by
  have e : 0 < s := by linarith
  refine ⟨s^2/B,by positivity,?_,(div_mul_cancel₀ _ p.ne').le⟩
  rw [abs_of_nonneg a,le_div_iff₀ p]
  nlinarith only [mul_le_mul_of_nonneg_left b a,sq_nonneg (s-q)]

theorem detected_iff (p : 0 < B) :
    detected ν β f L σ y T B ↔ B ≤ oddScore ν β L σ y T f := by
  constructor
  · rintro ⟨n,A,u,v,K,c,b,h⟩
    exact le_of_mul_le_mul_left (h.trans (family_signal ν β f u v c b)) c
  intro h
  obtain ⟨a,v,q,e⟩ := (block_best ν β L σ y T f).1
  rw [← e,score] at h
  obtain ⟨K,c,s,k⟩ := scalar (WallProjection.positive _) p h
  refine ⟨1,fun _ => a,fun _ => v,fun _ => q,K,c,fun _ => ?_,?_⟩
  · simpa [framed] using s
  simpa [framed] using k

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def slabMoments (D ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D*stamp x.1 ∧
    ∃ y, detected C.haar (C.beta b.2 m) F (w*R) σ y T (ε*(2*M.unitLoss i.val x))

theorem moments_iff {D ε : ℝ} (p : 0 < ε) (x : Box) (v : 0 < M.unitLoss i.val x) :
    M.slabMoments i D ε x ↔ M.captured i.property D ε x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have b : 0 < ε*(2*M.unitLoss i.val x) := by positivity
  constructor
  · rintro ⟨w,n,k,y,e⟩
    exact ⟨w,n,k,y,(detected_iff _ _ _ b).mp e⟩
  rintro ⟨w,n,k,y,e⟩
  exact ⟨w,n,k,y,(detected_iff _ _ _ b).mpr e⟩

theorem late_moments {D ε : ℝ} (p : 0 < ε) :
    (∃ᶠ x in late, M.slabMoments i D ε x) ↔ ∃ᶠ x in late, (M.wallTable i).captures D ε x := by
  rw [M.late_capture]
  have v := M.unitLoss_pos i.property
  constructor
  · exact fun h => (h.and_eventually v).mono fun x a =>
      (M.moments_iff i p x a.2).mp a.1
  exact fun h => (h.and_eventually v).mono fun x a =>
    (M.moments_iff i p x a.2).mpr a.1

end MatchedModel

theorem wall_moments_iff : WilsonLocalization ↔
    ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
      ∃ᶠ x in late, M.slabMoments i D ε x := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,q⟩ := h G
    exact ⟨M,i,D,ε,d,p,(M.late_moments i p).mpr q⟩
  intro h G
  obtain ⟨M,i,D,ε,d,p,q⟩ := h G
  exact ⟨M,i,D,ε,d,p,(M.late_moments i p).mp q⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.detected
#print axioms WilsonPublicCheck.SideMirror.scalar
#print axioms WilsonPublicCheck.SideMirror.detected_iff
#print axioms WilsonPublicCheck.MatchedModel.slabMoments
#print axioms WilsonPublicCheck.MatchedModel.moments_iff
#print axioms WilsonPublicCheck.MatchedModel.late_moments
#print axioms WilsonPublicCheck.wall_moments_iff
