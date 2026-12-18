import math.HistoryStatistics

/-!
# A common limit point for histories of finite controls

Allow arbitrary variation with laboratory size. If histories are linear
combinations of isometric operations, positivity bounds their averages
uniformly in the preparation and size. One ultrafilter selects a common
state. Every finite collection of its averages is approximated together
at arbitrarily large indices. No ordinary convergence or uniqueness is
claimed. The field domain may still have null histories.
-/
namespace Theory.LaboratoryCluster
open Filter Topology Metric LaboratoryLimit QubitFromModel
  QuantumTheory LocalVacuum HistoryStatistics LabInterference
noncomputable section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def generated (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] :=
  ∀ a : A, a ∈ Submodule.span ℂ {u : A | star u * u = 1}

theorem unit_bound (s : State A) (u : A) (hu : star u * u = 1) : ‖s.mean u‖ ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) s.vacuum (s.ket u)
  have he : ‖s.ket u‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),s.pair,hu,s.unit]
    simp
  rw [← s.create u,s.expectation,s.create,s.unit_norm,he,one_mul] at h
  exact h

theorem bounded (h : generated A) (a : A) :
    ∃ c : ℝ, ∀ s : State A, ‖s.mean a‖ ≤ c := by
  induction h a using Submodule.span_induction with
  | mem u hu => exact ⟨1,fun s => unit_bound s u hu⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c+d,fun s => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hc s) (hd s))
  | smul z x _ hx =>
    obtain ⟨c,hc⟩ := hx
    refine ⟨‖z‖ * c,fun s => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hc s) (norm_nonneg _)

variable (h : generated A) (U : Ultrafilter ℕ) (S : ℕ → State A)

include h in
theorem accumulation (a : A) :
    ∃ z, Tendsto (fun k => (S k).mean a) (U : Filter ℕ) (𝓝 z) := by
  obtain ⟨c,hc⟩ := bounded h a
  let f := fun k => (S k).mean a
  have ht : Tendsto f U (𝓟 (closedBall 0 c)) := by
    apply tendsto_principal.mpr
    exact Eventually.of_forall fun k => mem_closedBall.mpr (by rw [dist_zero_right]; exact hc _)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) c).ultrafilter_le_nhds
    (Ultrafilter.map f U) (by rw [Ultrafilter.coe_map]; exact ht)
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

include h in
theorem cluster :
    ∃ s : State A, ∀ a, Tendsto (fun k => (S k).mean a) (U : Filter ℕ) (𝓝 (s.mean a)) := by
  have conv := accumulation h U S
  exact ⟨State.pointwiseLimit S U conv, State.tendsto_mean S U conv⟩

/-- The same index works for all observables in each finite set. -/
def Approximable (z : State A) :=
  ∀ (K : Finset A) (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ∀ a ∈ K,
    dist ((S k).mean a) (z.mean a) < ε

omit [StarModule ℂ A] in
theorem approximable_of_tendsto {l : Filter ℕ} [l.NeBot] (later : l ≤ atTop)
    (s : State A) (hs : ∀ a, Tendsto (fun k => (S k).mean a) l (𝓝 (s.mean a))) :
    Approximable S s := by
  intro K ε hε N
  have hl : ∀ᶠ k in l, N ≤ k := (eventually_ge_atTop N).filter_mono later
  have he : ∀ᶠ k in l, ∀ a ∈ K, dist ((S k).mean a) (s.mean a) < ε :=
    (eventually_all_finset K).mpr fun a _ => Metric.tendsto_nhds.mp (hs a) ε hε
  exact (hl.and he).exists

include h in
theorem exists_approximable : ∃ s : State A, Approximable S s := by
  obtain ⟨s,hs⟩ := cluster h (Ultrafilter.of atTop) S
  exact ⟨s, approximable_of_tendsto S (Ultrafilter.of_le _) s hs⟩

omit [StarModule ℂ A] in
/-- Even without ordinary convergence, all cluster states preserve
equalities that hold up to vanishing errors. -/
theorem Approximable.equal {s : State A} (hs : Approximable S s) (a b : A)
    (hu : Tendsto (fun k => (S k).mean b - (S k).mean a) atTop (𝓝 0)) :
    s.mean b = s.mean a := by
  classical
  by_contra hn
  let ε := dist (s.mean b) (s.mean a) / 3
  have hp : 0 < ε := div_pos (dist_pos.mpr hn) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hu ε hp)
  obtain ⟨k,hk,h⟩ := hs {a,b} ε hp N
  have hb := h b (by simp)
  have ha := h a (by simp)
  have hd : dist ((S k).mean b) ((S k).mean a) < ε := by
    rw [dist_eq_norm]
    simpa only [dist_zero_right] using hN k hk
  have he := dist_triangle (s.mean b) ((S k).mean b) (s.mean a)
  rw [dist_comm (s.mean b) ((S k).mean b)] at he
  have hf := dist_triangle ((S k).mean b) ((S k).mean a) (s.mean a)
  unfold ε at *
  linarith

omit [StarModule ℂ A] in
theorem Approximable.unique_mean {s : State A} (hs : Approximable S s)
    (a : A) {z : ℂ} (hz : Tendsto (fun k => (S k).mean a) atTop (𝓝 z)) :
    s.mean a = z := by
  by_contra he
  let ε := dist (s.mean a) z / 2
  have hp : 0 < ε := half_pos (dist_pos.mpr he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hz ε hp)
  obtain ⟨k,hk,hk'⟩ := hs {a} ε hp N
  have e := dist_triangle (s.mean a) ((S k).mean a) z
  rw [dist_comm (s.mean a) ((S k).mean a)] at e
  have ea := hk' a (by simp)
  have eb := hN k hk
  unfold ε at *
  linarith

include h in
/-- On an algebra spanned by isometries, convergence of a single
observable is equivalent to agreement of all jointly approximable states
on that observable. No sequential compactness assumption is needed. -/
theorem tendsto_iff_agreement (a : A) (z : ℂ) :
    Tendsto (fun k => (S k).mean a) atTop (𝓝 z) ↔
      ∀ s : State A, Approximable S s → s.mean a = z := by
  refine ⟨fun hz s hs => hs.unique_mean S a hz, fun same => ?_⟩
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨s,hs⟩ := cluster h u S
  rw [← same s (approximable_of_tendsto S hu s hs)]
  exact hs a

include h in
/-- It is enough to compare the cluster states on any spanning family. -/
theorem converges_iff_agreement {D : Set A} (full : ∀ a, a ∈ Submodule.span ℂ D) :
    State.ConvergesAlong S atTop ↔ ∀ s t : State A, Approximable S s →
      Approximable S t → ∀ a ∈ D, s.mean a = t.mean a := by
  constructor
  · intro hc s t hs ht a _
    obtain ⟨z,hz⟩ := hc a
    exact (hs.unique_mean S a hz).trans (ht.unique_mean S a hz).symm
  · intro same
    obtain ⟨t,ht⟩ := exists_approximable h S
    exact State.converges_of_span S atTop full fun a ha =>
      ⟨t.mean a,(tendsto_iff_agreement h S a _).mpr fun s hs => same s t hs ht a ha⟩
end
end Theory.LaboratoryCluster
