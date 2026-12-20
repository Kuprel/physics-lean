import math.BMNBESScaling

/-!
# All bounded scaled roots have the same mode and the least root is among them
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology Set Real

structure Family (g : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop where
  solves : ∀ᶠ J in atTop, Solution J n g (x J)
  bounded : ∃ b : ℝ, ∀ᶠ J in atTop, J*x J ≤ b

variable {g : ℝ} {n : ℕ} {x : ℕ → ℝ}

theorem Family.mode (s : Family g n x) (hg : 0 < g) :
    Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n)) := by
  obtain ⟨b,hb⟩ := s.bounded
  have a : ∀ᶠ J : ℕ in atTop, (J:ℝ)*x J ∈ Icc 0 b := by
    filter_upwards [s.solves,hb] with J u v
    exact ⟨mul_nonneg (Nat.cast_nonneg _) u.pos.le,v⟩
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt a
  intro u _ h
  obtain ⟨f,t,k⟩ := h.exists_seq_tendsto
  have v := large_residual n hg k (X := x ∘ f) t
  have w : Tendsto (fun i => residual (f i) n g ((x ∘ f) i)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [k.eventually s.solves] with i y
    exact y.zero.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique v w)

theorem selected (hg : 0 < g) (hn : 0 < n) :
    Family g n (fun J => root J n g) := by
  have q : 0 < phaseSize n := by unfold phaseSize; positivity
  let u := 2*phaseSize n
  let y (J : ℕ) := u/(J:ℝ)
  have m : Tendsto (fun J : ℕ => J*y J) atTop (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with J h
    rw [show y J = u/J by rfl,mul_div_cancel₀ _ (by positivity)]
  have v := large_residual n hg tendsto_id m
  have r := small_angle tendsto_id m
  refine ⟨?_,u,?_⟩
  · filter_upwards [eventually_ge_atTop (2*n)] with J h
    exact root_solves hn h hg.le
  filter_upwards [eventually_ge_atTop (2*n),
    v.eventually (le_mem_nhds (show 0 < u - phaseSize n by unfold u; linarith)),
    r.eventually (gt_mem_nhds (show 0 < π/2 by positivity))] with J h z k
  have hJ : 0 < J := by omega
  have p : 0 ≤ y J := by unfold y u; positivity
  have e := root_le hn h hg.le (x := y J) ⟨p,k.le⟩ z
  rw [show y J = u/J by rfl,le_div_iff₀ (by positivity),mul_comm] at e
  exact e

end
end Theory.PlaneWave.BES
