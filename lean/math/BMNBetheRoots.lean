import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Actual solutions near a simple unperturbed mode
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Filter Topology Set

def Near (G : ℝ → ℝ → ℝ) (c : ℝ) :=
  ∀ᶠ p in 𝓝 ((0:ℝ),c), ContinuousAt (fun z : ℝ × ℝ => G z.1 z.2) p

variable {G : ℝ → ℝ → ℝ} {c : ℝ}

theorem Near.limit (h : Near G c) {α : Type*} {l : Filter α} {t y : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hy : Tendsto y l (𝓝 c)) :
    Tendsto (fun i => G (t i) (y i)) l (𝓝 (G 0 c)) :=
  h.self_of_nhds.tendsto.comp (ht.prodMk_nhds hy)

theorem Near.rate (h : Near G c) {α : Type*} {l : Filter α} {t y : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hy : Tendsto y l (𝓝 c)) (hn : ∀ᶠ i in l, t i ≠ 0)
    (he : ∀ᶠ i in l, y i-c = t i*G (t i) (y i)) :
    Tendsto (fun i => (y i-c)/t i) l (𝓝 (G 0 c)) := by
  apply (h.limit ht hy).congr'
  filter_upwards [hn,he] with i a b
  rw [b,mul_div_cancel_left₀ _ a]

theorem Near.interval (h : Near G c) {a b : ℝ → ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 c)) (hb : Tendsto b (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousOn (G t) (Icc (a t) (b t)) := by
  rw [Near,nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨_,ht,_,hu,h⟩ := h
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,(ha.Icc hb).eventually
    (eventually_smallSets_forall.mpr hu)] with t h₁ h₂
  intro u k
  exact ((h h₁ (h₂ _ k)).comp (f := fun x => (t,x)) (x := u)
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem Near.roots (h : Near G c) :
    ∃ y : ℝ → ℝ, Tendsto y (𝓝[>] 0) (𝓝 c) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), y t - c = t * G t (y t) := by
  classical
  let a (t : ℝ) := c+t*(G 0 c-1)
  let b (t : ℝ) := c+t*(G 0 c+1)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto a (𝓝[>] 0) (𝓝 c) := by
    simpa [a] using (ht.mul_const (G 0 c-1)).const_add c
  have hb : Tendsto b (𝓝[>] 0) (𝓝 c) := by
    simpa [b] using (ht.mul_const (G 0 c+1)).const_add c
  have r : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u ∈ Icc (a t) (b t), u - c = t * G t u := by
    filter_upwards [self_mem_nhdsWithin,h.interval ha hb,
      (h.limit ht ha).eventually (le_mem_nhds (by linarith : G 0 c-1 < G 0 c)),
      (h.limit ht hb).eventually (ge_mem_nhds (by linarith : G 0 c < G 0 c+1))]
      with t tp k l m
    change 0 < t at tp
    have ab : a t ≤ b t := by unfold a b; gcongr; linarith
    have f : ContinuousOn (fun u => u-c-t*G t u) (Icc (a t) (b t)) :=
      (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul k)
    have lo : a t - c - t * G t (a t) ≤ 0 := by
      unfold a at *
      linarith [mul_le_mul_of_nonneg_left l tp.le]
    have hi : 0 ≤ b t - c - t * G t (b t) := by
      unfold b at *
      linarith [mul_le_mul_of_nonneg_left m tp.le]
    obtain ⟨u,h₁,h₂⟩ := intermediate_value_Icc ab f (show (0:ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
    exact ⟨u,h₁,sub_eq_zero.mp h₂⟩
  let y (t : ℝ) := if h : ∃ u ∈ Icc (a t) (b t), u - c = t * G t u then h.choose else c
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ Icc (a t) (b t) ∧ y t-c = t*G t (y t) := by
    filter_upwards [r] with t q
    simp only [y,dite_eq_left q]
    exact q.choose_spec
  exact ⟨y,tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (k.mono fun _ d => d.1.1) (k.mono fun _ d => d.1.2),k.mono fun _ d => d.2⟩

end
end Theory.PlaneWave.Bethe
