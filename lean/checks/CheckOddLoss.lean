import math.WallProjection
import CheckOddProjectionValues

/-!
# The two losses in a Wilson odd-wall measurement

The two predictors are over all wall links and over the links shared
with the reflected slab. Each is a continuous score maximizer. The
difference of the two predictors and the even part of the second one
account for the full deficit, with equality.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (L : ℕ)

def fitted (A : Set (Link l)) (f P : C(Configuration g l,ℂ)) :=
  Reads A P ∧ ∀ a, Reads A a →
    moment (wilsonLaw g l β ν) f a = moment (wilsonLaw g l β ν) P a

theorem fit (W : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    ∃ P, fitted ν β W f P ∧ score (wilsonLaw g l β ν) f P = retained ν β W f := by
  have b := retained_best ν β W f
  obtain ⟨P,h,e⟩ := b.1
  refine ⟨P,⟨h,fun a u => WallProjection.normal fun t => ?_⟩,e⟩
  rw [e]
  refine b.2 ⟨_,?_,rfl⟩
  intro U V s
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,h U V s,u U V s]

theorem odd_fit (A : Set (Link l)) (f R : C(Configuration g l,ℂ))
    (r : fitted ν β (commonLinks L A) f R) :
    Reads A (oddPart L R) ∧
      score (wilsonLaw g l β ν) f (oddPart L R) =
        retained ν β (commonLinks L A) (oddPart L f) := by
  obtain ⟨p,q⟩ := (reads_common L A R).mp r.1
  have k : Reads A (oddPart L R) := by
    intro U V e
    simp only [oddPart,ContinuousMap.smul_apply,ContinuousMap.sub_apply,p U V e,q U V e]
  have normal (a : C(Configuration g l,ℂ)) (h : Reads A a)
      (s : ∀ U, a (middle L g l U) = -a U) :
      moment (wilsonLaw g l β ν) f a = moment (wilsonLaw g l β ν) (oddPart L R) a := by
    have u := (reads_common L A a).mpr
      ⟨h,fun U V e => by simp only [ContinuousMap.comp_apply,s,h U V e]⟩
    rw [r.2 a u,odd_adjoint,odd_fixed L s]
  have m := odd_best ν β L A f
  refine ⟨k,le_antisymm (m.2 ⟨_,k,odd_value L R,rfl⟩) ?_⟩
  obtain ⟨a,ha,hs,e⟩ := m.1
  rw [← e]
  exact WallProjection.optimal (normal _ k (odd_value L R)) (normal a ha hs)

def evenPart (f : C(Configuration g l,ℂ)) :=
  ((1:ℝ)/2) • (f + f.comp (middle L g l))

theorem even_eq (f : C(Configuration g l,ℂ)) :
    f - oddPart L f = evenPart L f := by
  unfold oddPart evenPart
  module

theorem loss (W A : Set (Link l)) (h : A ⊆ W) (f : C(Configuration g l,ℂ)) :
    let μ := wilsonLaw g l β ν
    let K := commonLinks L A
    ∃ P R, fitted ν β W f P ∧ fitted ν β K f R ∧
      retained ν β W f - retained ν β K (oddPart L f) =
        moment μ (P-R) (P-R) + moment μ (evenPart L R) (evenPart L R) := by
  obtain ⟨P,p,ep⟩ := fit ν β W f
  obtain ⟨R,r,_⟩ := fit ν β (commonLinks L A) f
  obtain ⟨k,e⟩ := odd_fit ν β L A f R r
  have u : Reads (commonLinks L A) (oddPart L R) :=
    (reads_common L A _).mpr ⟨k,fun U V b => by
      simp only [ContinuousMap.comp_apply,odd_value,k U V b]⟩
  refine ⟨P,R,p,r,?_⟩
  rw [← ep,← e,← even_eq]
  exact WallProjection.nested (p.2 P p.1)
    (p.2 R (r.1.mono (inter_subset_left.trans h))) (r.2 R r.1) (r.2 _ u)

variable (σ : Equiv.Perm Axis) (z : Site l)

theorem framed_full (e : l.val = 2*T) (f : C(Configuration g l,ℂ)) (v : InSlab T f) :
    retained ν β (coordinates σ z ⁻¹' walls l T) (f.comp (restore σ z g)) =
      rp ν β f f := by
  have h := retained_best ν β (coordinates σ z ⁻¹' walls l T) (f.comp (restore σ z g))
  have w := best_score ν β e f v
  have k : MeasurePreserving (frame σ g z) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν z β)
  have iden (a : C(Configuration g l,ℂ)) : (a.comp (restore σ z g)).comp (frame σ g z) = a :=
    ContinuousMap.ext fun U => congrArg a (restore_frame σ z U)
  have b (a : C(Configuration g l,ℂ)) :
      score (wilsonLaw g l β ν) f (a.comp (frame σ g z)) =
      score (wilsonLaw g l β ν) (f.comp (restore σ z g)) a := by
    have j := moment_map _ k (f.comp (restore σ z g)) a
    rw [iden] at j
    rw [score,score,j,moment_map _ k]
  apply le_antisymm
  · obtain ⟨a,u,p⟩ := h.1
    exact w.2 ⟨_,(reads_frame σ z _ a).mpr u,(b a).trans p⟩
  obtain ⟨a,u,p⟩ := w.1
  refine h.2 ⟨a.comp (restore σ z g),(reads_frame σ z _ _).mp ?_,?_⟩
  · rw [iden]
    exact u
  rw [← b,iden]
  exact p

theorem block_loss (e : l.val = 2*T) (f : C(Configuration g l,ℂ)) (v : InSlab T f) :
    let μ := wilsonLaw g l β ν
    let W := coordinates σ z ⁻¹' walls l T
    let A := (front l (2*L) ∪ walls l (2*L)) ∩ W
    let F := f.comp (restore σ z g)
    ∃ P R, fitted ν β W F P ∧ fitted ν β (commonLinks L A) F R ∧
      rp ν β f f - oddScore ν β L σ z T f =
        moment μ (P-R) (P-R) + moment μ (evenPart L R) (evenPart L R) := by
  have q := loss ν β L (coordinates σ z ⁻¹' walls l T)
    ((front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ z ⁻¹' walls l T))
    inter_subset_right (f.comp (restore σ z g))
  rw [framed_full ν β σ z e f v] at q
  exact q

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.fitted
#print axioms WilsonPublicCheck.SideMirror.fit
#print axioms WilsonPublicCheck.SideMirror.evenPart
#print axioms WilsonPublicCheck.SideMirror.odd_fit
#print axioms WilsonPublicCheck.SideMirror.even_eq
#print axioms WilsonPublicCheck.SideMirror.loss
#print axioms WilsonPublicCheck.SideMirror.framed_full
#print axioms WilsonPublicCheck.SideMirror.block_loss
