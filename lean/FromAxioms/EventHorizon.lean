import FromAxioms.NullInfinity

/-!
# The future event horizon as a topological boundary

On the full extension one must take the future halves of r = R. The
other halves bound a white hole. On the one-ended ingoing patch V > 0
the future event horizon is exactly r = R.

All frontier statements are at events in the open spacetime under
consideration, excluding spurious boundaries of the coordinate domain.
-/

namespace FromAxioms.EventHorizon
noncomputable section
open Set Filter Topology KruskalRadius KruskalCausal NullInfinity

def world : Set Event := {p | p.1 ∈ region}
def ingoing : Set Event := world ∩ {p | 0 < p.1.2}

theorem world_open : IsOpen world :=
  isOpen_lt (continuous_fst.fst.mul continuous_fst.snd) continuous_const

theorem ingoing_open : IsOpen ingoing :=
  world_open.inter (isOpen_lt continuous_const continuous_fst.snd)

private def shift (p : Event) (t : ℝ) : Event := ((p.1.1-t,p.1.2-t),p.2)

private theorem edge {D : Set Event} (hD : IsOpen D) {p : Event} (hp : p ∈ D)
    {f : Event → ℝ} (hf : Continuous f) (hs : ∀ t, f (shift p t) = f p - t) :
    p ∈ frontier (D ∩ {q | f q < 0}) ↔ f p = 0 := by
  have ho := hD.inter (isOpen_lt hf (continuous_const (y := 0)))
  rw [frontier, ho.interior_eq]
  constructor
  · rintro ⟨hc,hn⟩
    have hl : f p ≤ 0 := closure_minimal
      (show D ∩ {q | f q < 0} ⊆ {q | f q ≤ 0} from fun q h => (show f q < 0 from h.2).le)
      (isClosed_le hf continuous_const) hc
    exact hl.antisymm (le_of_not_gt fun h => hn ⟨hp,h⟩)
  intro he
  have ht : Tendsto (shift p) (𝓝[>] 0) (𝓝 p) := by
    have h : Continuous (shift p) := by unfold shift; fun_prop
    simpa [shift] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨mem_closure_of_tendsto ht ?_, fun h => he.not_lt h.2⟩
  filter_upwards [ht.eventually (hD.eventually_mem hp), self_mem_nhdsWithin] with t hd h
  refine ⟨hd, ?_⟩
  change f (shift p t) < 0
  rw [hs, he, zero_sub]
  exact neg_neg_of_pos h

variable {p : Event} {R : ℝ}

theorem right_end (hR : 0 < R) (hp : p ∈ world) :
    p ∈ frontier (past R true) ↔ p.1.1 = 0 := by
  have he : past R true = world ∩ {q | q.1.1 < 0} := Set.ext fun _ => escapes hR
  rw [he]
  exact edge world_open hp continuous_fst.fst (fun _ => rfl)

theorem left_end (hR : 0 < R) (hp : p ∈ world) :
    p ∈ frontier (past R false) ↔ p.1.2 = 0 := by
  have he : past R false = world ∩ {q | q.1.2 < 0} := Set.ext fun _ => escapes hR
  rw [he]
  exact edge world_open hp continuous_fst.snd (fun _ => rfl)

theorem both_ends (hR : 0 < R) (hp : p ∈ world) :
    p ∈ frontier (past R true ∪ past R false) ↔
      radius R p.1 = R ∧ 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 := by
  have he : past R true ∪ past R false = world ∩ {q | min q.1.1 q.1.2 < 0} := by
    ext q
    simp only [mem_union, escapes hR, ret, Bool.false_eq_true, ↓reduceIte,
      mem_inter_iff, world, mem_ofPred_eq, min_lt_iff]
    tauto
  rw [he, edge world_open hp (continuous_fst.fst.min continuous_fst.snd)
    (fun t => by simp [shift, min_sub_sub_right]), crossing hR hp]
  rcases le_total p.1.1 p.1.2 with h | h
  · rw [min_eq_left h]
    constructor
    · intro e
      exact ⟨Or.inl e, e.ge, e.ge.trans h⟩
    · rintro ⟨he' | he',hx,_⟩
      · exact he'
      · exact (h.trans he'.le).antisymm hx
  · rw [min_eq_right h]
    constructor
    · intro e
      exact ⟨Or.inr e, e.ge.trans h, e.ge⟩
    · rintro ⟨he' | he',_,hy⟩
      · exact (h.trans he'.le).antisymm hy
      · exact he'

/-- Every future segment from V > 0 stays in this patch. -/
theorem stays (hR : 0 < R) (hp : p ∈ ingoing) {q : Event} (hq : q ∈ world)
    (h : Reach R p q) : q ∈ ingoing :=
  ⟨hq, lt_of_lt_of_le hp.2 (causal hR h).2⟩

theorem one_end (hR : 0 < R) (hp : p ∈ ingoing) :
    p ∈ frontier (ingoing ∩ past R true) ↔ radius R p.1 = R := by
  have he : ingoing ∩ past R true = ingoing ∩ {q | q.1.1 < 0} := by
    ext q
    rw [mem_inter_iff, escapes hR, mem_inter_iff]
    exact and_congr_right fun h => and_iff_right h.1
  rw [he, edge ingoing_open hp continuous_fst.fst (fun _ => rfl), crossing hR hp.1]
  exact (or_iff_left (ne_of_gt hp.2)).symm

theorem schwarzschild_radius {G M c : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c)
    (hp : p ∈ ingoing) :
    p ∈ frontier (ingoing ∩ past (2 * G * M / c^2) true) ↔
      radius (2 * G * M / c^2) p.1 = 2 * G * M / c^2 :=
  one_end (by positivity) hp

end
end FromAxioms.EventHorizon
