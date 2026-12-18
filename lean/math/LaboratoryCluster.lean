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
variable {ι F : Type*} [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)

structure EnergyWindows (s : State A) : Prop where
  along₁ : ∀ (v : s.model.F) a u,
    resolved (fun t => inner ℂ v (s.model.j (B.move t u a)))
  along₂ : ∀ (v : s.model.F) a t,
    resolved (fun u => inner ℂ v (s.model.j (B.move t u a)))
end Samples
end
end Theory.LaboratoryCluster
