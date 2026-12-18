import math.SignalCalibration

/-!
# A uniform speed bound from a single missing edge

A family of transitive relations on space-time permits every displacement
at each positive speed realized anywhere in the family. This is a hypothesis
about the relations, with no topology on the set of frames. One positive
speed and one missing forward edge suffice to bound all the relations,
including edges whose durations are not known in advance to be positive.
-/
namespace Theory.SignalOrder
open SignalAccess

variable {F E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Speed of an edge with strictly positive duration. -/
def Recorded (R : F → E × ℝ → E × ℝ → Prop) (s : ℝ) : Prop :=
  ∃ i p q, R i p q ∧ 0 < (q-p).2 ∧ ‖(q-p).1‖ = s * (q-p).2

/-- At speed s, two straight segments suffice to fill the entire cone. -/
theorem fill [Nontrivial E] {R : E × ℝ → E × ℝ → Prop}
    (idle : ∀ p, R p p) (chain : ∀ p q z, R p q → R q z → R p z)
    {s : ℝ} (hs : 0 < s) (fly : ∀ p q, Flash s p q → R p q)
    (p q : E × ℝ) (h : ‖(q-p).1‖ ≤ s * (q-p).2) : R p q := by
  rcases (SignalCalibration.cone hs).mpr h with rfl|light|⟨⟨z,a,b⟩,_⟩
  · exact idle _
  · exact fly _ _ light
  exact chain _ _ _ (fly _ _ a) (fly _ _ b)

omit [NormedSpace ℝ E] in
/-- Once the positive-duration edges are bounded, no instantaneous
jump can change position. Otherwise waiting an arbitrarily short time
after that jump would give a positive-duration violation. -/
theorem same_position {R : E × ℝ → E × ℝ → Prop} {b : ℝ} (hb : 0 < b)
    (chain : ∀ p q z, R p q → R q z → R p z)
    (wait : ∀ (q : E × ℝ) t, q.2 ≤ t → R q (q.1,t))
    (bound : ∀ p q, R p q → 0 < (q-p).2 → ‖(q-p).1‖ ≤ b * (q-p).2)
    {p q : E × ℝ} (edge : R p q) (ht : q.2 ≤ p.2) : q.1 = p.1 := by
  by_contra ne
  have hd : 0 < ‖q.1-p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨t,ht',lt⟩ := exists_between (div_pos hd hb)
  have h := chain _ _ _ edge (wait q (p.2+t) (ht.trans (by linarith)))
  have upper : ‖q.1-p.1‖ ≤ b * t := by
    simpa using bound _ _ h (by simp [ht'])
  exact (not_lt_of_ge upper) (by simpa [mul_comm] using (lt_div_iff₀ hb).mp lt)

/-- A backward edge could be followed by a nonzero spatial displacement
ending exactly at the original time. The previous lemma excludes this. -/
theorem oriented [Nontrivial E] {R : E × ℝ → E × ℝ → Prop} {b v : ℝ}
    (hb : 0 < b) (hv : 0 < v)
    (chain : ∀ p q z, R p q → R q z → R p z)
    (inside : ∀ p q, ‖(q-p).1‖ ≤ v * (q-p).2 → R p q)
    (bound : ∀ p q, R p q → 0 < (q-p).2 → ‖(q-p).1‖ ≤ b * (q-p).2)
    (p q : E × ℝ) (edge : R p q) : 0 ≤ (q-p).2 ∧ ‖(q-p).1‖ ≤ b * (q-p).2 := by
  have wait (a : E × ℝ) (t : ℝ) (ha : a.2 ≤ t) : R a (a.1,t) := by
    apply inside
    simpa using mul_nonneg hv.le (sub_nonneg.mpr ha)
  have fixed {a z : E × ℝ} (h : R a z) (t : z.2 ≤ a.2) : z.1 = a.1 :=
    same_position hb chain wait bound h t
  rcases lt_trichotomy q.2 p.2 with lt|eq|gt
  · exfalso
    have hpos := fixed edge lt.le
    obtain ⟨e,unit,_⟩ := direction (0 : E)
    let r := v * (p.2 - q.2)
    have hr : 0 < r := mul_pos hv (sub_pos.mpr lt)
    let z : E × ℝ := (q.1 + r • e,p.2)
    have next : R q z := by
      apply inside
      change ‖q.1 + r • e - q.1‖ ≤ r
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,unit,mul_one]
    have eq := fixed (chain _ _ _ edge next) (le_refl p.2)
    have zero : r • e = 0 := by
      change q.1 + r • e = p.1 at eq
      exact add_left_cancel (show q.1 + r • e = q.1 + 0 by rw [add_zero,eq,hpos])
    have h := congrArg norm zero
    rw [norm_smul,Real.norm_of_nonneg hr.le,unit,mul_one,norm_zero] at h
    exact hr.ne' h
  · have hpos := fixed edge eq.le
    simp [eq,hpos]
  · exact ⟨(sub_pos.mpr gt).le,bound p q edge (sub_pos.mpr gt)⟩

/-- A single forward gap yields the same finite bound for every frame.
No maximum speed or closedness hypothesis enters this implication. -/
theorem of_missing [Nontrivial E] {R : F → E × ℝ → E × ℝ → Prop}
    (idle : ∀ i p, R i p p)
    (chain : ∀ i p q z, R i p q → R i q z → R i p z)
    (fly : ∀ s, 0 < s → Recorded R s → ∀ i p q, Flash s p q → R i p q)
    (moving : ∃ s, 0 < s ∧ Recorded R s)
    (missing : ∃ (i : F) (p q : E × ℝ), 0 < (q-p).2 ∧ ¬ R i p q) :
    ∃ b : ℝ, 0 < b ∧ ∀ i p q, R i p q →
      0 ≤ (q-p).2 ∧ ‖(q-p).1‖ ≤ b * (q-p).2 := by
  obtain ⟨i,x,y,t,no⟩ := missing
  obtain ⟨v,hv,seen⟩ := moving
  have cut (s : ℝ) (hs : 0 < s) (h : Recorded R s) : s * (y-x).2 < ‖(y-x).1‖ :=
    lt_of_not_ge fun he => no (fill (idle i) (chain i) hs (fly s hs h i) x y he)
  let b := ‖(y-x).1‖ / (y-x).2
  have hb : 0 < b := div_pos ((mul_pos hv t).trans (cut v hv seen)) t
  refine ⟨b,hb,fun j => oriented hb hv (chain j)
    (fill (idle j) (chain j) hv (fly v hv seen j)) ?_⟩
  intro p q edge dt
  let s := ‖(q-p).1‖ / (q-p).2
  have measured : Recorded R s := ⟨j,p,q,edge,dt,(div_mul_cancel₀ _ dt.ne').symm⟩
  apply (div_le_iff₀ dt).mp
  by_cases pos : 0 < s
  · exact ((lt_div_iff₀ t).mpr (cut s pos measured)).le
  exact (le_of_not_gt pos).trans hb.le

end Theory.SignalOrder
