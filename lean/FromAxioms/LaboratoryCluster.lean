import FromAxioms.HistoryStatistics

/-!
# A common limit point for histories of finite controls

Allow arbitrary variation with laboratory size. If histories are linear
combinations of isometric operations, positivity bounds their averages
uniformly in the preparation and size. One ultrafilter selects a common
state. Every finite collection of its averages is approximated together
at arbitrarily large indices. No ordinary convergence or uniqueness is
claimed. The field domain may still have null histories.
-/
namespace FromAxioms.LaboratoryCluster
open Filter Topology Metric LaboratoryLimit QuantumConsequences QubitFromModel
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
  choose f hf using accumulation h U S
  have one : f 1 = 1 := tendsto_nhds_unique (hf 1)
    (by simp only [State.unit]; exact tendsto_const_nhds)
  have lin : ∀ a b, f (a+b) = f a + f b := fun a b =>
    tendsto_nhds_unique (hf _) (by simpa only [map_add] using (hf a).add (hf b))
  have scalar : ∀ (c : ℂ) a, f (c • a) = c • f a := fun c a =>
    tendsto_nhds_unique (hf _) (by simpa only [map_smul] using (hf a).const_smul c)
  let L : A →ₗ[ℂ] ℂ := { toFun := f, map_add' := lin, map_smul' := scalar }
  have herm : ∀ a, f (star a) = star (f a) := fun a =>
    tendsto_nhds_unique (hf _) (by simpa only [State.hermitian] using (hf a).star)
  have pos : ∀ a, 0 ≤ (f (star a * a)).re := fun a =>
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hf _))
      (Eventually.of_forall fun k => (S k).positive a)
  exact ⟨⟨L,one,herm,pos⟩,hf⟩

section Samples
variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

omit [StarModule ℂ A] in
/-- A single finite preparation defines a positive history state.
Reuse the finite reconstruction at that fixed resolution. -/
theorem finite_state (k : ℕ) : ∃ s : State A, ∀ a, s.mean a = average rules P a k := by
  let P' : Samples ops A := ⟨fun _ => P.size k,fun _ => P.prepare k,
    fun _ => P.allowed k,fun _ => P.eval k⟩
  have hc : converges rules P' := fun a =>
    ⟨average rules P a k,tendsto_const_nhds⟩
  exact ⟨LaboratoryLimit.limit rules P' hc,fun a =>
    tendsto_nhds_unique (moments rules P' hc a) tendsto_const_nhds⟩

def approximable (s : State A) :=
  ∀ (K : Finset A) (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ∀ a ∈ K,
    dist (average rules P a k) (s.mean a) < ε

include h in
theorem experiments : ∃ s : State A, approximable rules P s := by
  choose T ht using finite_state rules P
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨s,hs⟩ := cluster h u T
  refine ⟨s,fun K ε hε N => ?_⟩
  have hl : ∀ᶠ k in (u : Filter ℕ), N ≤ k :=
    (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  have he : ∀ᶠ k in (u : Filter ℕ), ∀ a ∈ K, dist (average rules P a k) (s.mean a) < ε := by
    apply (eventually_all_finset K).mpr
    intro a _
    simpa only [ht] using Metric.tendsto_nhds.mp (hs a) ε hε
  exact (hl.and he).exists

variable {ι F : Type*} [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)

/-- Translation comparisons can be made before passing to any limit. -/
def uniform := ∀ t u a, Tendsto
  (fun k => average rules P (B.move t u a) k - average rules P a k) atTop (𝓝 0)

omit [StarModule ℂ A] in
theorem stationary (s : State A) (hs : approximable rules P s) (hu : uniform rules P B)
    (t u : ℝ) (a : A) : s.mean (B.move t u a) = s.mean a := by
  classical
  let b := B.move t u a
  by_contra hn
  let ε := dist (s.mean b) (s.mean a) / 3
  have hp : 0 < ε := div_pos (dist_pos.mpr hn) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (hu t u a) ε hp)
  obtain ⟨k,hk,h⟩ := hs {a,b} ε hp N
  have hb := h b (by simp)
  have ha := h a (by simp)
  have hd : dist (average rules P b k) (average rules P a k) < ε := by
    rw [dist_eq_norm]
    simpa only [dist_zero_right] using hN k hk
  have he := dist_triangle (s.mean b) (average rules P b k) (s.mean a)
  rw [dist_comm (s.mean b) (average rules P b k)] at he
  have hf := dist_triangle (average rules P b k) (average rules P a k) (s.mean a)
  unfold ε at *
  linarith

structure EnergyWindows (s : State A) : Prop where
  along₁ : ∀ (v : s.model.F) a u,
    resolved (fun t => inner ℂ v (s.model.j (B.move t u a)))
  along₂ : ∀ (v : s.model.F) a t,
    resolved (fun u => inner ℂ v (s.model.j (B.move t u a)))

include h in
/-- One port works for all jointly approximable states. The energy
tests are imposed on the state in use. A limit is available even
when there is more than one choice. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : uniform rules P B) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ s : State A, approximable rules P s →
      (∀ t u a, s.mean (B.move t u a) = s.mean a) ∧
      (EnergyWindows B s → ∃ T : Translates s B, Law B s T D E) := by
  obtain ⟨D⟩ := exists_port rules
  refine ⟨experiments h rules P,D,fun s hs => ?_⟩
  have same := stationary rules P B s hs hu
  refine ⟨same,fun win => ?_⟩
  let T : Translates s B := ⟨same,fun v a u => energy_floor (win.along₁ v a u),
    fun v a t => energy_floor (win.along₂ v a t)⟩
  exact ⟨T,exchange B s T D E⟩

end Samples
end
end FromAxioms.LaboratoryCluster
