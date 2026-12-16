import FromAxioms.CausalDiamonds

/-!
# Normal generators of the boundary of a future

Subdivide a continuous causal path using an open cover. A first step
from the source must follow a null normal unless there is a timelike
shortcut. A later step either continues the same null ray or admits
a shortcut at the corner. The two local geometric facts are inputs.
Global generation and the exclusion of shortcuts are consequences.
-/
namespace FromAxioms.CauchyFront
open Set
open scoped unitInterval
noncomputable section
variable {M P : Type*} [TopologicalSpace M]

structure LocalRays (D : Diamonds M) (S : P → M) (domain : Set (P × ℝ))
    (ray : P × ℝ → M) where
  paths : ∀ p q, D.J p q → ∃ c : I → M, Continuous c ∧ c 0 = p ∧ c 1 = q ∧
    ∀ a b, a ≤ b → D.J (c a) (c b)
  start : ∀ p, (p,0) ∈ domain ∧ ray (p,0) = S p
  patch : M → Set M
  cover : ∀ x, x ∈ patch x
  opened : ∀ x, IsOpen (patch x)
  initial : ∀ x p q, S p ∈ patch x → q ∈ patch x → D.J (S p) q → S p ≠ q →
    (∃ r, D.I (S r) q) ∨ ∃ r t, 0 < t ∧ (r,t) ∈ domain ∧ S r = S p ∧ ray (r,t) = q
  corner : ∀ x p t q, 0 < t → (p,t) ∈ domain → ray (p,t) ∈ patch x → q ∈ patch x →
    D.J (ray (p,t)) q → ray (p,t) ≠ q →
    D.I (S p) q ∨ ∃ u, t < u ∧ (p,u) ∈ domain ∧ ray (p,u) = q

theorem LocalRays.generate {D : Diamonds M} {S : P → M} {domain : Set (P × ℝ)}
    {ray : P × ℝ → M} (H : LocalRays D S domain ray)
    {p : P} {q : M} (hp : D.J (S p) q) (hq : ∀ r, ¬ D.I (S r) q) :
    ∃ r t, 0 ≤ t ∧ (r,t) ∈ domain ∧ ray (r,t) = q := by
  obtain ⟨c,hc,h0,h1,order⟩ := H.paths _ _ hp
  have avoid (a : I) (r : P) : ¬ D.I (S r) (c a) := by
    intro h
    have e := D.pull h (order a 1 (by exact le_top))
    rw [h1] at e
    exact hq r e
  obtain ⟨t,ht,mono,⟨m,hm⟩,step⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => (H.opened x).preimage hc) (fun a _ => mem_iUnion.mpr ⟨c a,H.cover _⟩)
  have reached (n : ℕ) : ∃ r u, 0 ≤ u ∧ (r,u) ∈ domain ∧ ray (r,u) = c (t n) := by
    induction n with
    | zero => exact ⟨p,0,le_rfl,(H.start p).1,by rw [ht,h0,(H.start p).2]⟩
    | succ n ih =>
      obtain ⟨r,u,hu,hmr,hr⟩ := ih
      have le := mono (Nat.le_succ n)
      obtain ⟨x,hx⟩ := step n
      have left : ray (r,u) ∈ H.patch x := hr.symm ▸
        (show c (t n) ∈ H.patch x from hx (left_mem_Icc.mpr le))
      have right : c (t (n+1)) ∈ H.patch x := hx (right_mem_Icc.mpr le)
      have hj : D.J (ray (r,u)) (c (t (n+1))) := by rw [hr]; exact order _ _ le
      by_cases he : ray (r,u) = c (t (n+1))
      · exact ⟨r,u,hu,hmr,he⟩
      rcases hu.eq_or_lt with h|h
      · subst u
        rw [(H.start r).2] at left hj he
        rcases H.initial _ _ _ left right hj he with ⟨v,hv⟩|⟨v,w,hw,hd,_,e⟩
        · exact (avoid _ v hv).elim
        exact ⟨v,w,hw.le,hd,e⟩
      rcases H.corner _ _ _ _ h hmr left right hj he with e|⟨v,hv,hd,e⟩
      · exact (avoid _ r e).elim
      exact ⟨r,v,(h.trans hv).le,hd,e⟩
  simpa only [hm m le_rfl,h1] using reached m
end
end FromAxioms.CauchyFront
