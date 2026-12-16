import FromAxioms.FiniteFront

/-!
# Generating the causal front from local continuations

An open cover need only test short steps on causal paths. Each step
either reaches the chronological future of the source or ends on a
future normal ray. The subdivision uses neither a flow nor a choice
of time coordinate on the spacetime.
-/
namespace FromAxioms.CausalPatches
open Set HorizonCuts
noncomputable section
variable {M P : Type*} [MetricSpace M] {J I : M → M → Prop}

def OnRay (domain : Set (P × ℝ)) (ray : P × ℝ → M) (q : M) : Prop :=
  ∃ p t, 0 ≤ t ∧ (p,t) ∈ domain ∧ ray (p,t) = q

structure Steps (J I : M → M → Prop) (s : P → M) (domain : Set (P × ℝ))
    (ray : P × ℝ → M) where
  start : ∀ p, (p,0) ∈ domain ∧ ray (p,0) = s p
  patch : M → Set M
  cover : ∀ x, x ∈ patch x
  opened : ∀ x, IsOpen (patch x)
  advance : ∀ x p t q, 0 ≤ t → (p,t) ∈ domain → ray (p,t) ∈ patch x → q ∈ patch x →
    J (ray (p,t)) q → ray (p,t) ≠ q → q ∈ reach I (range s) ∨ OnRay domain ray q

namespace Steps
variable {s : P → M} {domain : Set (P × ℝ)} {ray : P × ℝ → M}
    (H : Steps J I s domain ray)

include H in
theorem generate (paths : Paths J) (pull : ∀ {x y z}, I x y → J y z → I x z)
    (q : M) (hq : q ∈ front J I (range s)) : OnRay domain ray q := by
  obtain ⟨⟨_,⟨p,rfl⟩,hj⟩,hn⟩ := hq
  obtain ⟨c,hc,h0,h1⟩ := paths _ _ hj
  let f := (Icc (0:ℝ) 1).domRestrict c
  have order (a b : Icc (0:ℝ) 1) (h : a ≤ b) : J (f a) (f b) := hc.2 _ _ a.property.1 h b.property.2
  obtain ⟨t,ht,mono,⟨m,hm⟩,step⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => (H.opened x).preimage hc.1.domRestrict) (fun a _ => mem_iUnion.mpr ⟨f a,H.cover _⟩)
  have reached (n : ℕ) : OnRay domain ray (f (t n)) := by
    induction n with
    | zero =>
      rw [ht]
      exact ⟨p,0,le_rfl,(H.start p).1,(H.start p).2.trans h0.symm⟩
    | succ n ih =>
      obtain ⟨r,u,hu,hd,hr⟩ := ih
      have le := mono (Nat.le_succ n)
      obtain ⟨x,hx⟩ := step n
      have hj' := order _ _ le
      have left : f (t n) ∈ H.patch x := hx (left_mem_Icc.mpr le)
      have right : f (t (n+1)) ∈ H.patch x := hx (right_mem_Icc.mpr le)
      rw [← hr] at left hj'
      by_cases he : ray (r,u) = f (t (n+1))
      · exact ⟨r,u,hu,hd,he⟩
      refine (H.advance x r u _ hu hd left right hj' he).resolve_left ?_
      rintro ⟨a,ha,hi⟩
      apply hn
      have hq : J (f (t (n+1))) q := by
        rw [← h1]
        exact hc.2 _ _ (t (n+1)).property.1 (t (n+1)).property.2 le_rfl
      exact ⟨a,ha,pull hi hq⟩
  have e := reached m
  rw [hm m le_rfl] at e
  exact h1 ▸ (show OnRay domain ray (c 1) from e)

include H in
theorem penrose [PreconnectedSpace M] [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (S : Section J) (C : Chronology J I)
    (pull : ∀ {x y z}, I x y → J y z → I x z)
    (noncompact : ¬IsCompact (S.F ∩ S.G))
    (hs : Continuous s) (cont : ContinuousOn ray domain)
    (R : P → NormalRay)
    (chart : ∀ p t, 0 ≤ t → (p,t) ∈ domain → ∃ T : Tube (R p).K t,
      T.Shortcut ((R p).V 0) → ray (p,t) ∈ reach I (range s))
    (reg : ∀ p t, (p,t) ∈ domain → (R p).RegularData t)
    (ric : ∀ p t, (p,t) ∈ domain → 0 ≤ ((R p).K t).trace)
    (trapped : ∀ p, ((R p).V 0).trace < 0)
    (hc : Continuous fun p => ((R p).V 0).trace) :
    ∃ p t, 0 ≤ t ∧ (p,t) ∉ domain :=
  incomplete_of_rays S C s domain ray noncompact hs cont R (H.generate S.paths pull)
    chart reg ric trapped hc
end Steps
end
end FromAxioms.CausalPatches
