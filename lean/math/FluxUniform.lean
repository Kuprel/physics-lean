import math.FluxSequence

/-!
# Uniform control of the small-hole signal

The response uses a bulk derivative at positive height. Pointwise
convergence and the translation estimate give uniform convergence
on the entire closed unit disk, including its boundary.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open Filter Topology Metric Multipole

def positions := closedBall (0:ℂ) 1

theorem mem_positions (z : ℂ) : z ∈ positions ↔ ‖z‖ ≤ 1 := by
  rw [positions,mem_closedBall,dist_zero_right]

variable {N q : ℕ} {Y : ℝ} {P : ℕ → ℂ} {p : ℂ} {L : ℕ → ℕ}

theorem signal_bound (q : ℕ) (hy : 0 < Y) :
    ∃ C : ℝ, ∀ n, cell n ∈ Set.Ioc (0:ℝ) 1 → ∀ x ∈ positions, ∀ y ∈ positions,
      dist (response x q Y (cell n)) (response y q Y (cell n)) ≤ C * dist x y := by
  obtain ⟨C,c⟩ := move_bound (window_smooth q hy)
  refine ⟨C,fun n hn x hx y h => ?_⟩
  rw [dist_eq_norm,dist_eq_norm,response_eq _ _ hy,response_eq _ _ hy]
  exact c _ _ _ ((mem_positions x).mp hx) ((mem_positions y).mp h) hn

theorem signal_cont (hn : cell N ∈ Set.Ioc (0:ℝ) 1) (q : ℕ) (hy : 0 < Y) :
    ContinuousOn (fun z => response z q Y (cell N)) positions := by
  obtain ⟨C,c⟩ := signal_bound q hy
  apply LipschitzOnWith.continuousOn (K := C.toNNReal)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y h => (c N hn x hx y h).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

theorem compact_signal (h : ∀ n, P n ∈ positions) (hp : p ∈ positions)
    (e : Tendsto P atTop (𝓝 p)) (t : Tendsto L atTop atTop)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun n => dist (-window q Y (P n)) (response (P n) q Y (cell (L n))))
      atTop (𝓝 0) := by
  obtain ⟨C,c⟩ := signal_bound q hy
  have a := (response_limit p u hy).comp (cell_limit.comp t)
  have b : Tendsto (fun n => response (P n) q Y (cell (L n)) - response p q Y (cell (L n)))
      atTop (𝓝 0) := by
    have z := (e.dist (tendsto_const_nhds (x := p))).const_mul C
    rw [dist_self,mul_zero] at z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [t.eventually cell_range] with n hn
    rw [← dist_eq_norm]
    exact c _ hn _ (h n) _ hp
  have v := (((window_smooth q hy).continuous.tendsto p).comp e).neg
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,dist_self] using v.dist (b.add a)

theorem uniform_signal (u : 2 ≤ q) (hy : 0 < Y) :
    TendstoUniformlyOn (fun N p => response p q Y (cell N))
      (fun p => -window q Y p) atTop positions := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  push Not at h
  choose L hL P hp bad using h
  obtain ⟨p,a,φ,r,d⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq hp
  have t : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  have b := compact_signal (fun n => hp (φ n)) a d (t.comp r.tendsto_atTop) u hy
  obtain ⟨n,hn⟩ := (b.eventually (gt_mem_nhds hε)).exists
  exact (bad (φ n)).not_gt hn

end
end Theory.Droplet.Flux
