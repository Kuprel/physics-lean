import math.BMNBESRelative
import math.BMNBESLargeRoots

/-!
# The double scaling limit with arbitrary vanishing effective coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq waveNumber band)

variable {ι : Type*} {l : Filter ι} {K : ι → ℕ} {G X : ι → ℝ} {u : ℝ}

theorem running_freq (hK : Tendsto K l atTop) (a : Tendsto G l (𝓝 0))
    (t : Tendsto (fun i => K i*X i) l (𝓝 u)) :
    Tendsto (fun i => freq (K i) (G i) (X i)) l (𝓝 1) := by
  simpa only [freq,band,zero_mul,add_zero,sqrt_one] using
    ((a.mul ((large_wave hK t).pow 2)).const_add 1).sqrt

theorem running_residual (n : ℕ) (hK : Tendsto K l atTop) (a : Tendsto G l (𝓝[>] 0))
    (t : Tendsto (fun i => K i*X i) l (𝓝 u)) :
    Tendsto (fun i => residual (K i) n (G i) (X i)) l (𝓝 (u-phaseSize n)) := by
  have h : ∀ᶠ i in l, 0 < coupling (K i) (G i) := by
    filter_upwards [hK.eventually (eventually_gt_atTop 0),a.eventually self_mem_nhdsWithin]
      with i hi q
    exact coupling_pos hi q
  have b := small_angle hK t
  have w := running_freq hK (a.mono_right nhdsWithin_le_nhds) t
  have q := (base_limit b w le_rfl).add (extra_flat h b w (by simp))
  have r := ((t.add b).sub_const (phaseSize n)).sub ((b.mul (w.sub_const 1)).mul q)
  simpa only [residual,response,add_mul,one_mul,add_zero,zero_mul,sub_zero] using r

variable {n : ℕ} {g x : ℕ → ℝ}

theorem running_mode (a : Tendsto g atTop (𝓝[>] 0))
    (s : ∀ᶠ J in atTop, Solution J n (g J) (x J))
    {b : ℝ} (hb : ∀ᶠ J in atTop, J*x J ≤ b) :
    Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n)) := by
  have p : ∀ᶠ J : ℕ in atTop, (J:ℝ)*x J ∈ Icc 0 b := by
    filter_upwards [s,hb] with J u v
    exact ⟨mul_nonneg (Nat.cast_nonneg _) u.pos.le,v⟩
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt p
  intro u _ h
  obtain ⟨f,t,k⟩ := h.exists_seq_tendsto
  have v := running_residual n k (a.comp k) (X := x ∘ f) t
  have w : Tendsto (fun i => residual (f i) n ((g ∘ f) i) ((x ∘ f) i)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [k.eventually s] with i y
    exact y.zero.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique v w)

theorem running_selected (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*root J n (g J)) atTop (𝓝 (phaseSize n)) := by
  have q : 0 < phaseSize n := by unfold phaseSize; positivity
  let u := 2*phaseSize n
  let y (J : ℕ) := u/(J:ℝ)
  have m : Tendsto (fun J : ℕ => J*y J) atTop (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with J h
    exact (mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)).symm
  have v := running_residual n tendsto_id a m
  have r := small_angle tendsto_id m
  apply running_mode (x := fun J => root J n (g J)) (b := u) a
  · filter_upwards [eventually_ge_atTop (2*n),a.eventually self_mem_nhdsWithin] with J h hg
    exact root_solves hn h (show 0 < g J from hg).le
  filter_upwards [eventually_ge_atTop (2*n),a.eventually self_mem_nhdsWithin,
    v.eventually (le_mem_nhds (show 0 < u - phaseSize n by unfold u; linarith)),
    r.eventually (gt_mem_nhds (show 0 < π/2 by positivity))] with J h hg z k
  have hJ : 0 < J := by omega
  have p : 0 ≤ y J := by unfold y u; positivity
  have e := root_le hn h (show 0 < g J from hg).le (x := y J) ⟨p,k.le⟩ z
  rw [show y J = u/J by rfl,le_div_iff₀ (by positivity),mul_comm] at e
  exact e

end
end Theory.PlaneWave.BES
