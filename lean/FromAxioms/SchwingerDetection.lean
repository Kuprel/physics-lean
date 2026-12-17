import FromAxioms.SchwingerMoving

/-!
# Detecting the joint boundary by compact spacetime tests

A compact time test detects the boundary at a specified spatial position.
Continuity in the four spatial displacements then gives a compact spatial
test inside any prescribed neighborhood of that position.
-/
namespace FromAxioms.SchwingerDetection
open Filter Topology MeasureTheory Set
open SchwingerParameters
open SchwingerProfiles (Gaps)
open SchwingerMoving (Space Test Joint move joint)
open SchwartzSlice (slice)
open SmearFourth (Weak)
open scoped ContDiff
noncomputable section
variable {t : ℝ} (ht : Weak t) (a : Setup)

theorem tensor {g : Space → ℝ} (d : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (p : FiniteEdge.Test (Fin 3)) (c : HasCompactSupport ⇑p) :
    ∃ q : Test, HasCompactSupport ⇑q ∧ tsupport ⇑q ⊆ tsupport g ×ˢ tsupport ⇑p ∧
      ∀ x, slice x q = g x • p := by
  let h : Space × Gaps → ℂ := fun z => g z.1 • p z.2
  have r : tsupport h ⊆ tsupport g ×ˢ tsupport ⇑p := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change h z ≠ 0 at hz
    exact ⟨subset_tsupport _ (fun e => hz (by simp [h,e])),
      subset_tsupport _ (fun e => hz (by simp [h,e]))⟩
  have j : HasCompactSupport h :=
    (k.isCompact.prod c.isCompact).of_isClosed_subset (isClosed_tsupport _) r
  have v : ContDiff ℝ ∞ h := (d.comp contDiff_fst).smul ((p.smooth ⊤).comp contDiff_snd)
  refine ⟨j.toSchwartzMap v,j,r,fun x => ?_⟩
  ext u
  rw [SchwartzSlice.apply]
  rfl

theorem continuous (f : Probes a.width) (p : FiniteEdge.Test (Fin 3)) :
    Continuous (fun x => law ht a (move a f x) p) := by
  have h := (boundary_family ht a).joint.comp ((SchwingerMoving.continuous a f).prodMk
    (continuous_const (y := p)))
  exact h

def Detected (L : Joint) (x : Space) :=
  ∀ V : Set Space, IsOpen V → x ∈ V → ∀ U : Set Gaps, IsOpen U → U.Nonempty →
    ∃ q : Test, HasCompactSupport ⇑q ∧ tsupport ⇑q ⊆ V ×ˢ U ∧ L q ≠ 0

theorem detect (f : Probes a.width) {x : Space}
    (s : SchwingerUniqueness.FullSupport (law ht a (move a f x))) :
    Detected (joint ht a f) x := by
  intro V o v U w u
  obtain ⟨p,c,b,n⟩ := s U w u
  let F := fun y => law ht a (move a f y) p
  have h : Continuous F := continuous ht a f p
  by_contra! bad
  have e : ∀ᵐ y ∂volume, y ∈ V → F y = 0 := by
    refine o.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h.locallyIntegrable.locallyIntegrableOn V) ?_
    intro g d k r
    obtain ⟨q,j,m,l⟩ := tensor d k p c
    have z := bad q j (m.trans (Set.prod_mono r b))
    rw [SchwingerMoving.evaluate] at z
    simp_rw [l,ContinuousLinearMap.map_smul_of_tower] at z
    exact z
  have m := (o.inter (isOpen_ne_fun h (continuous_const (y := (0:ℂ))))).measure_pos volume
    ⟨x,v,n⟩
  have z : volume {y | ¬(y ∈ V → F y = 0)} = 0 := ae_iff.mp e
  refine m.ne' (measure_mono_null ?_ z)
  intro y hy q
  exact hy.2 (q hy.1)

theorem origin (f : Probes a.width) : move a f 0 = f := by
  funext i
  apply Subtype.ext
  ext x
  exact congrArg (f i).val (sub_zero x)

theorem at_origin (f : Probes a.width)
    (s : SchwingerUniqueness.FullSupport (law ht a f)) :
    Detected (joint ht a f) 0 := by
  apply detect
  rwa [origin]

def Region (L : Joint) :=
  ∃ V : Set Space, IsOpen V ∧ 0 ∈ V ∧ ∀ x ∈ V, Detected L x

theorem region (f : Probes a.width)
    (s : SchwingerUniqueness.FullSupport (law ht a f)) : Region (joint ht a f) := by
  obtain ⟨p,_,_,n⟩ := s univ isOpen_univ univ_nonempty
  let V := {x | law ht a (move a f x) p ≠ 0}
  have o : IsOpen V := isOpen_ne_fun (continuous ht a f p) continuous_const
  have v : 0 ∈ V := by simpa only [V,mem_ofPred_eq,origin] using n
  refine ⟨V,o,v,fun x j => detect ht a f ?_⟩
  have q : ∃ u, (∀ i, 0 < u i) ∧ moment ht a (move a f x) u ≠ 0 := by
    by_contra! e
    have r := FiniteIdentity.unique (represents ht a (move a f x)) FiniteIdentity.zero e
    exact j (by rw [r]; rfl)
  obtain ⟨u,h,k⟩ := q
  exact (continuation ht a _).detects (represents ht a _) h k

end
end FromAxioms.SchwingerDetection
