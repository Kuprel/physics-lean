import FromAxioms.CauchyShadow
import FromAxioms.NullTube

/-!
# Finite affine reach contradicts a noncompact Cauchy section

Only a continuous family of rays on a single compact interval is
needed once there is a bound on the affine times of front points.
The bound follows here from Jacobi focusing and the index argument.
-/
namespace FromAxioms.CausalPatches
open Set HorizonCuts Raychaudhuri
noncomputable section
variable {M P : Type*} [MetricSpace M] [PreconnectedSpace M]
    [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    {J I : M → M → Prop} (S : Section J) (C : Chronology J I)
    (source : P → M) (domain : Set (P × ℝ)) (ray : P × ℝ → M)

include C in
theorem incomplete_of_bound (noncompact : ¬IsCompact (S.F ∩ S.G))
    (hs : Continuous source) (cont : ContinuousOn ray domain)
    (limit : P → ℝ) (hc : Continuous limit)
    (bound : (∀ p t, 0 ≤ t → (p,t) ∈ domain) →
      ∀ q ∈ front J I (range source), ∃ p t, 0 ≤ t ∧ t ≤ limit p ∧ ray (p,t) = q) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  by_contra! all
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  have cover : front J I (range source) ⊆ ray '' (univ ×ˢ Icc 0 L) := by
    intro q hq
    obtain ⟨p,t,ht,ht',he⟩ := bound all q hq
    exact ⟨(p,t),⟨mem_univ _,ht,ht'.trans (hL ⟨p,mem_univ _,rfl⟩)⟩,he⟩
  have h := isCompact_range hs
  have compact := ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (cont.mono (fun q hq => all q.1 q.2 hq.2.1))).of_isClosed_subset (S.closed_front C h) cover
  exact noncompact (S.compact_of_front C h (range_nonempty _) compact)

include C in
theorem incomplete_of_rays (noncompact : ¬IsCompact (S.F ∩ S.G))
    (hs : Continuous source) (cont : ContinuousOn ray domain)
    (R : P → NormalRay)
    (generate : ∀ q ∈ front J I (range source),
      ∃ p t, 0 ≤ t ∧ (p,t) ∈ domain ∧ ray (p,t) = q)
    (chart : ∀ p t, 0 ≤ t → (p,t) ∈ domain → ∃ T : Tube (R p).K t,
      T.Shortcut ((R p).V 0) → ray (p,t) ∈ reach I (range source))
    (reg : ∀ p t, (p,t) ∈ domain → (R p).RegularData t)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ ((R p).K t).trace)
    (trapped : ∀ p, ((R p).V 0).trace < 0)
    (hc : Continuous fun p => ((R p).V 0).trace) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  apply incomplete_of_bound S C source domain ray noncompact hs cont
    (fun p => 2 / |((R p).V 0).trace|)
    (continuous_const.div hc.abs fun p => abs_ne_zero.mpr (trapped p).ne)
  intro all q hq
  obtain ⟨p,t,ht,hdom,rfl⟩ := generate q hq
  obtain ⟨T,interp⟩ := chart p t ht hdom
  have index := T.index (fun r hr => (reg p r (all p r hr.1)).cont.continuousWithinAt)
    (fun h => hq.2 (interp h))
  have hi : expansion (R p).J (R p).V 0 = ((R p).V 0).trace := by
    simp [expansion,deformation,(R p).initial]
  obtain ⟨s,hs,he⟩ := focus (R p).J (R p).V (R p).K 0 (by rw [hi]; exact trapped p)
    (fun u hu => (reg p u (all p u hu.1)).normal)
    (fun _ hu => (R p).symmetric hu.1 fun u h => reg p u (all p u h.1))
    (fun u hu => ric p u (all p u hu.1))
  have hle : t ≤ s := le_of_not_gt fun h => (R p).no_focal ⟨hs.1,h⟩
    (fun r hr => reg p r (all p r hr.1)) index he
  exact ⟨p,t,ht,hle.trans (by simpa [hi] using hs.2),rfl⟩
end
end FromAxioms.CausalPatches
