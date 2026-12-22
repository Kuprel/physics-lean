import math.SchwingerDetection
import physics.SchwingerMoving

/-!
# Detecting the joint boundary by compact spacetime tests

A compact time test detects the boundary at a specified spatial position.
Continuity in the four spatial displacements then gives a compact spatial
test inside any prescribed neighborhood of that position.
-/
namespace Theory.SchwingerDetection
open Filter Topology MeasureTheory Set
open SchwingerParameters
open SchwingerProfiles (Gaps)
open SchwingerMoving (Space Test Joint move joint)
open SchwartzSlice (slice)
open SmearFourth (Weak)
open scoped ContDiff
noncomputable section
variable {t : ℝ} (ht : Weak t) (a : Setup)

theorem continuous (f : Probes a.width) (p : FiniteEdge.Test (Fin 3)) :
    Continuous (fun x => law ht a (move a f x) p) := by
  have h := (boundary_family ht a).joint.comp ((SchwingerMoving.continuous a f).prodMk
    (continuous_const (y := p)))
  exact h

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

theorem at_origin (f : Probes a.width)
    (s : SchwingerUniqueness.FullSupport (law ht a f)) :
    Detected (joint ht a f) 0 := by
  apply detect
  rwa [origin]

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
end Theory.SchwingerDetection
