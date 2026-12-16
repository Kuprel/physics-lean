import FromAxioms.HorizonCuts

/-!
# Trapped surfaces and the compact-front argument

The hypotheses separate the remaining causal geometry from focusing.
The labels include both future null normals over a compact trapped surface.
The front is closed, its points are generated without a prior focal point,
and its projection along the timelike flow onto the Cauchy slice is open.
-/
namespace FromAxioms.HorizonCuts
open Set Raychaudhuri
noncomputable section

theorem incomplete {P M Slice : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace M] [TopologicalSpace Slice] [T2Space Slice] [PreconnectedSpace Slice]
    (domain : Set (P × ℝ)) (ray : P × ℝ → M) (flow : M → Slice)
    (J V K : P → ℝ → Screen)
    (continuous_ray : ContinuousOn ray domain) (projection : Continuous flow)
    (jac : ∀ p t, (p,t) ∈ domain → Deviation (J p) (V p) (K p) t)
    (tw : ∀ p t, (p,t) ∈ domain → (deformation (J p) (V p) t).IsSymm)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ (K p t).trace)
    (trapped : ∀ p, expansion (J p) (V p) 0 < 0)
    (hc : Continuous fun p => expansion (J p) (V p) 0)
    (front : Set M) (closed : IsClosed front) (ne : front.Nonempty)
    (generate : ∀ x ∈ front, ∃ p t, 0 ≤ t ∧ ray (p,t) = x ∧
      ∀ s ∈ Ico 0 t, (J p s).det ≠ 0)
    (openImage : IsOpen (flow '' front)) (noncompact : ¬IsCompact (univ : Set Slice)) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain := by
  by_contra! all
  let L := fun p => 2 / |expansion (J p) (V p) 0|
  have cont : Continuous L := continuous_const.div hc.abs fun p =>
    abs_ne_zero.mpr (trapped p).ne
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image cont.continuousOn
  have cover : front ⊆ ray '' (univ ×ˢ Icc 0 b) := by
    intro x hx
    obtain ⟨p,t,ht,he,reg⟩ := generate x hx
    obtain ⟨s,hs,hf⟩ := focus (J p) (V p) (K p) 0 (trapped p)
      (fun u hu => jac p u (all p u hu.1))
      (fun u hu => tw p u (all p u hu.1))
      (fun u hu => ric p u (all p u hu.1))
    have hts : t ≤ s := le_of_not_gt fun h => reg s ⟨hs.1,h⟩ hf
    have hsb : s ≤ L p := by simpa [L] using hs.2
    exact ⟨(p,t), ⟨mem_univ _,ht,hts.trans (hsb.trans (hb ⟨p,mem_univ _,rfl⟩))⟩,he⟩
  have compact : IsCompact front :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (continuous_ray.mono (fun q hq => all q.1 q.2 hq.2.1))).of_isClosed_subset closed cover
  have hi := compact.image projection
  have eq : flow '' front = univ := IsClopen.eq_univ ⟨hi.isClosed, openImage⟩ (ne.image flow)
  exact noncompact (eq ▸ hi)
end
end FromAxioms.HorizonCuts
