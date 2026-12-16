import FromAxioms.CausalLorentz

/-!
# Recovering time order from unoriented timelike worldlines

The two frame charts send straight timelike worldlines into straight
timelike worldlines. No regularity, choice of parameter or ordering is
required on a line. Even in one spatial dimension, a single positive
clock reading then fixes the orientation at every event.
-/

namespace FromAxioms.WorldlineOrder

open CausalCone
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Containment suffices. The parameter in the image may depend on
the event in any way. The direction of a line is chosen future-pointing
only to describe its set of points, which uses all real parameters. -/
def PreservesWorldlines (f : E × ℝ → E × ℝ) : Prop :=
  ∀ p v : E × ℝ, ‖v.1‖ < v.2 →
    ∃ q w : E × ℝ, ‖w.1‖ < w.2 ∧ ∀ t : ℝ, ∃ s : ℝ, f (p + t • v) = q + s • w

def Comparable (p q : E × ℝ) := Before p q ∨ Before q p

omit [InnerProductSpace ℝ E] in
theorem Comparable.symm {p q : E × ℝ} (h : Comparable p q) : Comparable q p := Or.symm h

theorem strict_time {p q : E × ℝ} (h : Before p q) : p.2 < q.2 := by
  have hh := ((before_iff p q).mp h).2
  exact sub_pos.mp hh

omit [InnerProductSpace ℝ E] in
theorem before_trans {p q r : E × ℝ} (h : Before p q) (k : Before q r) : Before p r := by
  unfold Before at *
  rw [show r - p = (r - q) + (q - p) by abel, Prod.fst_add, Prod.snd_add]
  exact (norm_add_le _ _).trans_lt (add_lt_add k h)

private theorem along {v : E × ℝ} (hv : ‖v.1‖ < v.2) (p : E × ℝ)
    {s t : ℝ} (hst : s < t) : Before (p + s • v) (p + t • v) := by
  rw [Before, add_sub_add_left_eq_sub, ← sub_smul, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst), smul_eq_mul]
  exact mul_lt_mul_of_pos_left hv (sub_pos.mpr hst)

theorem comparable_image {f : E × ℝ ≃ E × ℝ} (h : PreservesWorldlines f)
    {p q : E × ℝ} (hp : Before p q) : Comparable (f p) (f q) := by
  obtain ⟨x, w, hw, he⟩ := h p (q - p) hp
  obtain ⟨s, hs⟩ := he 0
  obtain ⟨t, ht⟩ := he 1
  rw [zero_smul, add_zero] at hs
  rw [one_smul, add_sub_cancel] at ht
  have hne : s ≠ t := by
    intro e
    have eq := f.injective (hs.trans (by rw [e, ← ht]))
    exact (strict_time hp).ne (congrArg Prod.snd eq)
  rw [hs, ht]
  exact hne.lt_or_gt.imp (along hw x) (along hw x)

theorem comparable_iff {f : E × ℝ ≃ E × ℝ} (h : PreservesWorldlines f)
    (k : PreservesWorldlines f.symm) (p q : E × ℝ) : Comparable p q ↔ Comparable (f p) (f q) := by
  constructor
  · rintro (a|a)
    · exact comparable_image h a
    · exact (comparable_image h a).symm
  · rintro (a|a)
    · simpa using comparable_image k a
    · simpa using (comparable_image k a).symm

/-- Two points in the same future cone need not be unrelated. A third
point close to the cone boundary can be chosen unrelated to both. -/
private theorem bridge {e : E} (he : ‖e‖ = 1) {p q r : E × ℝ}
    (hq : Before p q) (hr : Before p r) :
    ∃ s, Before p s ∧ ¬Comparable q s ∧ ¬Comparable r s := by
  let T := max q.2 r.2 - p.2
  have ht : 0 < T := sub_pos.mpr ((strict_time hq).trans_le (le_max_left _ _))
  let δ := min ((q - p).2 - ‖(q - p).1‖) ((r - p).2 - ‖(r - p).1‖)
  have hd : 0 < δ := lt_min (sub_pos.mpr hq) (sub_pos.mpr hr)
  let s : E × ℝ := (p.1 + T • e, p.2 + T + δ)
  have hn : ‖(s - p).1‖ = T := by
    simp [s, norm_smul, he, Real.norm_eq_abs, abs_of_pos ht]
  have aux (x : E × ℝ) (hx : x.2 ≤ max q.2 r.2)
      (hm : δ ≤ (x - p).2 - ‖(x - p).1‖) : ¬Comparable x s := by
    have hnorm := norm_sub_norm_le (s - p).1 (x - p).1
    rw [hn, ← Prod.fst_sub, sub_sub_sub_cancel_right] at hnorm
    rintro (h|h)
    · unfold Before at h
      rw [Prod.snd_sub] at h hm
      have hs : s.2 = p.2 + T + δ := rfl
      linarith
    · have h' := strict_time h
      change p.2 + (max q.2 r.2 - p.2) + δ < x.2 at h'
      linarith
  refine ⟨s, ?_, aux q (le_max_left _ _) (min_le_left _ _),
    aux r (le_max_right _ _) (min_le_right _ _)⟩
  rw [Before, hn, Prod.snd_sub]
  change T < p.2 + T + δ - p.2
  linarith

private theorem propagate {f : E × ℝ → E × ℝ} {p q r : E × ℝ} {e : E}
    (he : ‖e‖ = 1) (h : ∀ x y, Comparable x y ↔ Comparable (f x) (f y))
    (hq : Before p q) (hr : Before p r) (hf : Before (f p) (f q)) :
    Before (f p) (f r) := by
  obtain ⟨s, hs, hqs, hrs⟩ := bridge he hq hr
  have hfs : Before (f p) (f s) := by
    rcases (h p s).mp (Or.inl hs) with a|a
    · exact a
    · exact (hqs ((h q s).mpr (Or.inr (before_trans a hf)))).elim
  rcases (h p r).mp (Or.inl hr) with a|a
  · exact a
  · exact (hrs ((h r s).mpr (Or.inl (before_trans a hfs)))).elim

omit [InnerProductSpace ℝ E] in
theorem common_future (p q : E × ℝ) : ∃ r, Before p r ∧ Before q r := by
  refine ⟨(0, max (p.2 + ‖p.1‖) (q.2 + ‖q.1‖) + 1), ?_, ?_⟩
  · simp only [Before, Prod.fst_sub, Prod.snd_sub, zero_sub, norm_neg]
    linarith [le_max_left (p.2 + ‖p.1‖) (q.2 + ‖q.1‖)]
  · simp only [Before, Prod.fst_sub, Prod.snd_sub, zero_sub, norm_neg]
    linarith [le_max_right (p.2 + ‖p.1‖) (q.2 + ‖q.1‖)]

omit [InnerProductSpace ℝ E] in
private theorem reversed (x y : E × ℝ) : Before (-x) (-y) ↔ Before y x := by
  rw [Before, Before, neg_sub_neg]

/-- A single oriented timelike pair fixes the choice on every pair.
All other events are compared using common future points. -/
theorem orient {e : E} (he : ‖e‖ = 1) {f : E × ℝ ≃ E × ℝ}
    (h : ∀ x y, Comparable x y ↔ Comparable (f x) (f y))
    {p q : E × ℝ} (hp : Before p q) (hf : Before (f p) (f q)) : CausalAuto f := by
  let g := fun x => -f (-x)
  have hg : ∀ x y, Comparable x y ↔ Comparable (g x) (g y) := by
    intro x y
    have a := h (-y) (-x)
    simp only [Comparable, reversed] at a
    simpa only [g, Comparable, reversed] using a
  have all (x y : E × ℝ) (hx : Before x y) : Before (f x) (f y) := by
    obtain ⟨r, hpr, hxr⟩ := common_future p x
    have hfr := propagate he h hp hpr hf
    have hx' := propagate he hg ((reversed r p).mpr hpr) ((reversed r x).mpr hxr)
      (by simpa only [g, neg_neg, reversed] using hfr)
    simp only [g, neg_neg, reversed] at hx'
    exact propagate he h hxr hx hx'
  refine fun x y => ⟨all x y, fun hxy => ?_⟩
  rcases (h x y).mpr (Or.inl hxy) with ha | ha
  · exact ha
  · exact (lt_asymm (strict_time hxy) (strict_time (all y x ha))).elim

/-- No continuity of the coordinate change or of its parametrizations
is assumed. Nontrivial space provides one direction for the bridge. -/
theorem causal_of_worldlines [Nontrivial E] {f : E × ℝ ≃ E × ℝ}
    (h : PreservesWorldlines f) (k : PreservesWorldlines f.symm)
    (ht : 0 < rate f) : CausalAuto f := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [show e = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h0 : Before (0 : E × ℝ) (0, 1) := by simp [Before]
  apply orient he (comparable_iff h k) h0
  rcases comparable_image h h0 with h1 | h1
  · exact h1
  · exact (lt_asymm (sub_pos.mp ht) (strict_time h1)).elim

end
end FromAxioms.WorldlineOrder
