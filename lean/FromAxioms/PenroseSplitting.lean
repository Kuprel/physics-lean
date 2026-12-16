import FromAxioms.CauchyFront
import FromAxioms.NullIndex

/-!
# Penrose focusing in a globally split spacetime

The causal input is a Cauchy splitting with closed causal relation.
For the variational input, every causally reachable point outside the
chronological future is reached along a normal ray of nonnegative
index. No assumption about the topology of the front, the focal
times of the rays, or their initial expansion away from t = 0 is used.
-/
namespace FromAxioms.CauchyFront
open Set HorizonCuts Raychaudhuri

theorem penrose {X P : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (C : Causality X) (S : P → Event X) (hs : Continuous S)
    (noncompact : ¬ IsCompact (univ : Set X))
    (domain : Set (P × ℝ)) (ray : P × ℝ → Event X) (R : P → NormalRay)
    (cont : ContinuousOn ray domain)
    (reg : ∀ p t, (p,t) ∈ domain → (R p).RegularData t)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ ((R p).K t).trace)
    (trapped : ∀ p, ((R p).V 0).trace < 0)
    (hc : Continuous fun p => ((R p).V 0).trace)
    (maximize : ∀ q ∈ C.cone S, q ∈ C.future S ∨
      ∃ p t, 0 ≤ t ∧ ray (p,t) = q ∧ Minimizing ((R p).V 0) (R p).K t) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  by_contra! all
  have init (p : P) : expansion (R p).J (R p).V 0 = ((R p).V 0).trace := by
    simp [expansion,deformation,(R p).initial]
  have symm (p : P) (t : ℝ) (ht : 0 ≤ t) :
      (deformation (R p).J (R p).V t).IsSymm :=
    (R p).symmetric ht fun s h => reg p s (all p s h.1)
  have f := HorizonCuts.incomplete (domain ∩ (univ ×ˢ Ici 0)) ray Prod.fst
    (fun p => (R p).J) (fun p => (R p).V) (fun p => (R p).K)
    (cont.mono inter_subset_left) continuous_fst (fun p t ht => (reg p t ht.1).normal)
    (fun p t ht => symm p t ht.2.2) (fun p t ht => ric p t ht.1)
    (fun p => by rw [init]; exact trapped p) (by simpa only [init] using hc)
    (C.front S) (C.closed_front S hs) (C.present S hs)
    (by
      intro q hq
      obtain ⟨p,t,ht,he,h⟩ := (maximize q hq.1).resolve_left hq.2
      exact ⟨p,t,ht,he,fun s hst => (R p).no_focal hst
        (fun r hr => reg p r (all p r hr.1)) h⟩)
    (C.projection S hs) noncompact
  obtain ⟨p,t,ht,he⟩ := f
  exact he ⟨all p t ht,mem_univ _,ht⟩
end FromAxioms.CauchyFront
