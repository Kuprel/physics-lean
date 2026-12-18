import math.CauchyNeighborhood

/-!
# Global comparison by the first possible point of disagreement
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

variable {M : Type} [MetricSpace M] {Y : Type} {a : ℝ}

abbrev Law (M Y : Type) := M → (M → Y) → Prop

/-- An equation holds on some neighborhood, including at the point. -/
def Near (P : Law M Y) (u : M → Y) (p : M) :=
  ∀ᶠ q in 𝓝 p, P q u

/-- The local comparison may depend on the vertex neighborhood.
Both the equations and the sources can differ outside the shadow. -/
def LocalComparison (S : Slicing M) (P Q : Law M Y) (same : M → Prop) :=
  ∀ z : M, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 z, ∀ s, |s-S.t p| < δ →
    ∀ u v : M → Y, (∀ q ∈ S.shadow s p, Near P u q) →
      (∀ q ∈ S.shadow s p, Near Q v q) →
      (∀ q ∈ S.shadow s p, same q) →
      (∀ q ∈ S.shadow s p, S.t q = s → u q = v q) → u p = v p

theorem closer {t δ : ℝ} (hn : t ≠ a) (hd : 0 < δ) :
    ∃ s, ((a < s ∧ s < t) ∨ (t < s ∧ s < a)) ∧
      |s-t| < δ ∧ |s-a| < |t-a| := by
  rcases hn.lt_or_gt with l|l
  · obtain ⟨s,ls,hs⟩ := exists_between (lt_min l (show t < t+δ by linarith))
    obtain ⟨p,q⟩ := lt_min_iff.mp hs
    refine ⟨s,Or.inr ⟨ls,p⟩,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr ls)]
      linarith
    rw [abs_of_neg (sub_neg.mpr p),abs_of_neg (sub_neg.mpr l)]
    linarith
  obtain ⟨s,hs,ls⟩ := exists_between (max_lt l (show t-δ < t by linarith))
  obtain ⟨p,q⟩ := max_lt_iff.mp hs
  refine ⟨s,Or.inl ⟨p,ls⟩,?_,?_⟩
  · rw [abs_of_neg (sub_neg.mpr ls)]
    linarith
  rw [abs_of_pos (sub_pos.mpr p),abs_of_pos (sub_pos.mpr l)]
  linarith

variable {S : Slicing M} {p : M} {P Q : Law M Y} {same : M → Prop} {u v : M → Y}

theorem LocalComparison.global (comp : LocalComparison S P Q same)
    (hu : ∀ q ∈ S.shadow a p, Near P u q) (hv : ∀ q ∈ S.shadow a p, Near Q v q)
    (hs : ∀ q ∈ S.shadow a p, same q)
    (h0 : ∀ q ∈ S.shadow a p, S.t q = a → u q = v q) : u p = v p := by
  by_contra h
  let B := {q ∈ S.shadow a p | u q ≠ v q}
  have sub : closure B ⊆ S.shadow a p :=
    closure_minimal (fun _ hx => hx.1) (S.compact a p).isClosed
  obtain ⟨z,hz,m⟩ := ((S.compact a p).of_isClosed_subset isClosed_closure sub).exists_isMinOn
    ⟨p,subset_closure (show p ∈ B from ⟨S.self _ _,h⟩)⟩
    (show Continuous (fun x => |S.t x - a|) from (S.time.sub continuous_const).abs).continuousOn
  obtain ⟨δ,d,cmp⟩ := comp z
  obtain ⟨s,r,nb⟩ : ∃ s, (s = a ∨ |s-a| < |S.t z-a|) ∧
      ∀ᶠ x in 𝓝 z, |s-S.t x| < δ ∧ s ∈ uIcc a (S.t x) := by
    by_cases e : S.t z = a
    · have ht := ((continuous_const (y:=a) |>.sub S.time).abs).continuousAt
        (x := z)
      exact ⟨a,Or.inl rfl,(ht.eventually (gt_mem_nhds (by simpa [e] using d))).mono
        (fun _ he => ⟨he,left_mem_uIcc⟩)⟩
    obtain ⟨s,l,hδ,hr⟩ := closer e d
    refine ⟨s,Or.inr hr,?_⟩
    have ht := ((continuous_const (y:=s) |>.sub S.time).abs).continuousAt
      (x := z) |>.eventually (gt_mem_nhds hδ)
    rcases l with l|l
    · filter_upwards [ht,(S.time.tendsto z).eventually (lt_mem_nhds l.2)] with x hx hy
      exact ⟨hx,mem_uIcc.mpr (Or.inl ⟨l.1.le,hy.le⟩)⟩
    filter_upwards [ht,(S.time.tendsto z).eventually (gt_mem_nhds l.1)] with x hx hy
    exact ⟨hx,mem_uIcc.mpr (Or.inr ⟨hy.le,l.2.le⟩)⟩
  obtain ⟨x,⟨c,hδ,hl⟩,hx⟩ := mem_closure_iff_nhds.mp hz _ (cmp.and nb)
  have incl := (S.shorter hl).trans (S.nested hx.1)
  refine hx.2 (c s hδ u v (fun q k => hu _ (incl k)) (fun q k => hv _ (incl k))
    (fun q k => hs _ (incl k)) ?_)
  intro q hq he
  rcases r with rfl|r
  · exact h0 q (incl hq) he
  by_contra heq
  have l : |S.t z-a| ≤ |S.t q-a| := m (subset_closure (show q ∈ B from ⟨incl hq,heq⟩))
  rw [he] at l
  exact l.not_gt r

end
end Theory.CauchyEvolution
