import FromAxioms.ScreenVariation

/-!
# Penrose incompleteness with an affine lifetime bound

The parameter p labels a point of the compact trapped surface and a
choice of future null normal. The domain is the affine existence
domain for those geodesics. Only local causal geometry, the Cauchy
crossing property and smooth variations of existing compact segments
are used. The conclusion gives a particular normal geodesic whose
future lifetime is at most 2/|θ₀| for its own initial expansion.
-/
namespace FromAxioms.NullVariation
open Set HorizonCuts CausalPatches
noncomputable section
variable {M P : Type*} [MetricSpace M] [PreconnectedSpace M]
    [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    {J I : M → M → Prop} {s : P → M} {domain : Set (P × ℝ)} {ray : P × ℝ → M}

theorem missing (S : Section J) (C : Chronology J I)
    (noncompact : ¬IsCompact (S.F ∩ S.G))
    (hs : Continuous s) (cont : ContinuousOn ray domain)
    (limit : P → ℝ) (hc : Continuous limit)
    (bound : ∀ q ∈ front J I (range s), ∃ p t, t ∈ Icc 0 (limit p) ∧ ray (p,t) = q) :
    ∃ p t, t ∈ Icc 0 (limit p) ∧ (p,t) ∉ domain := by
  by_contra! all
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  let K : Set (P × ℝ) := (univ ×ˢ Icc 0 L) ∩ {x | x.2 ≤ limit x.1}
  have compact : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).inter_right (isClosed_le continuous_snd (hc.comp continuous_fst))
  have sub : K ⊆ domain := fun x h => all x.1 x.2 ⟨h.1.2.1,h.2⟩
  have cover : front J I (range s) ⊆ ray '' K := by
    intro q hq
    obtain ⟨p,t,ht,e⟩ := bound q hq
    exact ⟨(p,t),⟨⟨mem_univ _,ht.1,ht.2.trans (hL ⟨p,mem_univ _,rfl⟩)⟩,ht.2⟩,e⟩
  have src := isCompact_range hs
  exact noncompact (S.compact_of_front C src (range_nonempty _)
    ((compact.image_of_continuousOn (cont.mono sub)).of_isClosed_subset (S.closed_front C src) cover))

omit [TopologicalSpace P] [CompactSpace P] [Nonempty P] in
theorem lifetime {p : P} {L : ℝ} (start : (p,0) ∈ domain)
    (initial : ∀ t u, 0 ≤ u → u ≤ t → (p,t) ∈ domain → (p,u) ∈ domain)
    (extend : ∀ t, 0 ≤ t → (p,t) ∈ domain → ∃ u > t, (p,u) ∈ domain)
    (miss : ∃ t ∈ Icc 0 L, (p,t) ∉ domain) :
    ∃ T ∈ Ioc 0 L, ∀ t, 0 ≤ t → ((p,t) ∈ domain ↔ t < T) := by
  obtain ⟨b,hb,hb'⟩ := miss
  let D := {t : ℝ | 0 ≤ t ∧ (p,t) ∈ domain}
  have ne : D.Nonempty := ⟨0,le_rfl,start⟩
  have top (t : ℝ) (ht : t ∈ D) : t ≤ L :=
    (lt_of_not_ge fun h => hb' (initial t b hb.1 h ht.2)).le.trans hb.2
  have bd : BddAbove D := ⟨L,fun _ => top _⟩
  have lt (t) (ht : t ∈ D) : t < sSup D := by
    obtain ⟨u,h,e⟩ := extend _ ht.1 ht.2
    exact h.trans_le (le_csSup bd (show u ∈ D from ⟨ht.1.trans h.le,e⟩))
  refine ⟨sSup D,⟨lt 0 ⟨le_rfl,start⟩,csSup_le ne top⟩,fun t ht => ⟨fun h => lt _ ⟨ht,h⟩,?_⟩⟩
  intro h
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup ne h
  exact initial u t ht hu'.le hu.2

theorem Atlas.penrose (N : Atlas J I s domain ray) (S : Section J) (C : Chronology J I)
    (pull : ∀ {x y z}, I x y → J y z → I x z)
    (noncompact : ¬IsCompact (S.F ∩ S.G)) (hs : Continuous s) (cont : ContinuousOn ray domain)
    (initial : ∀ p t u, 0 ≤ u → u ≤ t → (p,t) ∈ domain → (p,u) ∈ domain)
    (extend : ∀ p t, 0 ≤ t → (p,t) ∈ domain → ∃ u > t, (p,u) ∈ domain)
    (A : P → Screen) (K : P → ℝ → Screen)
    (hk : ∀ p L, (p,L) ∈ domain → ∀ i, ContinuousOn (fun t => K p t i i) (Icc 0 L))
    (vary : ∀ p L, 0 < L → (p,L) ∈ domain → ∀ i, Nonempty
      (Variation I (range s) (ray (p,L)) i (A p i i) L (fun t => K p t i i)))
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ (K p t).trace)
    (trapped : ∀ p, (A p).trace < 0) (hc : Continuous fun p => (A p).trace) :
    ∃ p T, T ∈ Ioc 0 (2/|(A p).trace|) ∧
      ∀ t, 0 ≤ t → ((p,t) ∈ domain ↔ t < T) := by
  have bound (q : M) (hq : q ∈ front J I (range s)) :
      ∃ p t, t ∈ Icc 0 (2/|(A p).trace|) ∧ ray (p,t) = q := by
    obtain ⟨p,t,ht,hd,rfl⟩ := (N.steps C).generate S.paths pull q hq
    refine ⟨p,t,⟨ht,?_⟩,rfl⟩
    rcases ht.eq_or_lt with e|e
    · rw [← e]; positivity
    apply deadline e (hk p t hd) (fun u hu => ric p u (initial p t u hu.1 hu.2 hd)) (trapped p)
    intro i
    obtain ⟨V⟩ := vary p t e hd i
    exact le_of_not_gt fun h => hq.2 (V.shortcut e (hk p t hd i) h)
  obtain ⟨p,t,ht,hd⟩ := missing S C noncompact hs cont (fun p => 2/|(A p).trace|)
    (continuous_const.div hc.abs fun p => abs_ne_zero.mpr (trapped p).ne) bound
  exact ⟨p,lifetime (N.start p).1 (initial p) (extend p) ⟨t,ht,hd⟩⟩
end
end FromAxioms.NullVariation
