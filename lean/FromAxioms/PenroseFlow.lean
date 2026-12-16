import FromAxioms.LocalNullRays
import FromAxioms.CauchyTime
import FromAxioms.AchronalRay

/-!
# Penrose incompleteness with local ray hypotheses

Start on the spacetime itself with compact causal diamonds, a Cauchy
time function, a complete timelike flow and local normal and corner
properties. A noncompact zero slice, null convergence and a compact
trapped source then force a future normal ray to end at finite affine
parameter. The domains record all parameters of the maximal rays.
-/
namespace FromAxioms.CauchyFront.TimedFlow
open Set HorizonCuts
noncomputable section
variable {M P : Type*} [TopologicalSpace M] [PreconnectedSpace M] {D : Diamonds M}
    (F : TimedFlow D)

theorem slice_preconnected : PreconnectedSpace F.Slice := by
  let f : M → F.Slice := fun p => (F.split p).1
  have h : Function.Surjective f := by
    intro x
    exact ⟨F.split.symm (x,0),by simp [f]⟩
  have e := isPreconnected_univ.image f F.split.continuous.fst.continuousOn
  rw [image_univ,h.range_eq] at e
  exact preconnectedSpace_iff_univ.mpr e

theorem incomplete [T2Space M] [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (noncompact : ¬ IsCompact (univ : Set F.Slice))
    (S : P → M) (hs : Continuous S)
    (domain : Set (P × ℝ)) (ray : P × ℝ → M) (R : P → NormalRay)
    (cont : ContinuousOn ray domain)
    (localRays : LocalRays D S domain ray)
    (charts : ∀ p t, 0 ≤ t → (p,t) ∈ domain → ∃ T : Tube (R p).K t,
      T.Shortcut ((R p).V 0) → ∃ r, D.I (S r) (ray (p,t)))
    (reg : ∀ p t, (p,t) ∈ domain → (R p).RegularData t)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ ((R p).K t).trace)
    (trapped : ∀ p, ((R p).V 0).trace < 0)
    (hc : Continuous fun p => ((R p).V 0).trace) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  let _ := F.slice_preconnected
  apply penrose_of_charts F.causality (F.split ∘ S) (F.split.continuous.comp hs)
    noncompact domain (F.split ∘ ray) R (F.split.continuous.comp_continuousOn cont)
    reg ric trapped hc
  rintro q ⟨⟨p,hp⟩,outside⟩
  change D.J (F.split.symm (F.split (S p))) (F.split.symm q) at hp
  rw [Homeomorph.symm_apply_apply] at hp
  have future (r : P) (h : D.I (S r) (F.split.symm q)) :
      q ∈ F.causality.future (F.split ∘ S) := by
    refine ⟨r,?_⟩
    change D.I (F.split.symm (F.split (S r))) (F.split.symm q)
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨r,t,ht,hd,he⟩ := localRays.generate hp fun r h => outside (future r h)
  obtain ⟨T,hT⟩ := charts r t ht hd
  refine ⟨r,t,ht,by rw [Function.comp_apply,he,Homeomorph.apply_symm_apply],T,?_⟩
  intro h
  obtain ⟨a,ha⟩ := hT h
  rw [he] at ha
  exact future a ha
end
end FromAxioms.CauchyFront.TimedFlow
