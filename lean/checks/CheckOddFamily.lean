import math.WallFamily
import checks.CheckWallFrontier

/-!
# Many weak odd wall detectors

The bounds are on ordinary Wilson moments between explicit detectors
and the target. There is no conditional expectation in the hypotheses.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory WallFamily MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {L T : ℕ} {ι : Type*} [Fintype ι]
  {σ : Equiv.Perm Axis} {y : Site l} {A : ι → C(Configuration g l,ℂ)}
  {K : ℝ}

def framed (σ : Equiv.Perm Axis) (y : Site l) (A : ι → C(Configuration g l,ℂ)) :=
  fun i => (A i).comp (frame σ g y)

theorem odd_combine (p : ∀ i, OddBlock L (A i)) (c : ι → ℝ) (k : ℝ) :
    OddBlock L (k • WallFamily.combine c A) := by
  constructor
  · intro U V h
    simp only [WallFamily.combine,ContinuousMap.smul_apply,ContinuousMap.sum_apply,fun i => (p i).1 U V h]
  intro U
  simp only [WallFamily.combine,ContinuousMap.smul_apply,ContinuousMap.sum_apply,fun i => (p i).2 U,
    smul_neg,Finset.sum_neg_distrib]

theorem on_walls (q : ∀ i, OnWalls T (framed σ y A i)) (c : ι → ℝ) (k : ℝ) :
    OnWalls T (k • WallFamily.combine c (framed σ y A)) := by
  intro U V h
  simp only [WallFamily.combine,ContinuousMap.smul_apply,ContinuousMap.sum_apply,fun i => q i U V h]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (f : C(Configuration g l,ℂ))

theorem family_score (p : ∀ i, OddBlock L (A i)) (q : ∀ i, OnWalls T (framed σ y A i))
    (c : ι → ℝ) (k : ℝ) :
    score (wilsonLaw g l β ν) f (k • WallFamily.combine c (framed σ y A)) ≤
      oddScore ν β L σ y T f := by
  have eq : (k • WallFamily.combine c A).comp (frame σ g y) = k • WallFamily.combine c (framed σ y A) := by
    apply ContinuousMap.ext
    intro U
    simp only [framed,WallFamily.combine,ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.comp_apply]
  apply (block_best ν β L σ y T f).2
  exact ⟨_,odd_combine p c k,by rw [eq]; exact on_walls q c k,by rw [eq]⟩

theorem family_signal (p : ∀ i, OddBlock L (A i)) (q : ∀ i, OnWalls T (framed σ y A i))
    (u : 0 < K)
    (b : ∀ i, ∑ j, |moment (wilsonLaw g l β ν) (framed σ y A i) (framed σ y A j)| ≤ K) :
    ∑ i, (moment (wilsonLaw g l β ν) f (framed σ y A i))^2 ≤
      K * oddScore ν β L σ y T f :=
  (exact_overlaps _ _ f u b).trans
    (mul_le_mul_of_nonneg_left (family_score ν β f p q _ _) u.le)

theorem family_oriented (p : ∀ i, OddBlock L (A i)) (q : ∀ i, OnWalls T (framed σ y A i))
    (u : 0 < K)
    (b : ∀ i, ∑ j, max (moment (wilsonLaw g l β ν) (framed σ y A i) (framed σ y A j)) 0 ≤ K)
    {a : ι → ℝ} (z : ∀ i, 0 ≤ a i)
    (e : ∀ i, a i ≤ moment (wilsonLaw g l β ν) f (framed σ y A i)) :
    ∑ i, (a i)^2 ≤ K * oddScore ν β L σ y T f :=
  (oriented _ _ f a u b z e).trans
    (mul_le_mul_of_nonneg_left (family_score ν β f p q a _) u.le)

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.framed
#print axioms WilsonPublicCheck.SideMirror.odd_combine
#print axioms WilsonPublicCheck.SideMirror.on_walls
#print axioms WilsonPublicCheck.SideMirror.family_score
#print axioms WilsonPublicCheck.SideMirror.family_signal
#print axioms WilsonPublicCheck.SideMirror.family_oriented
