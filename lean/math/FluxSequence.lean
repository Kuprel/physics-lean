import math.FluxReading
import math.FluxStability

/-!
# A shrinking flux quantum with a moving center
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open Filter Topology

def cell (N : ℕ) := (N:ℝ)⁻¹

theorem cell_limit : Tendsto cell atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem cell_zero : Tendsto cell atTop (𝓝 0) := cell_limit.mono_right nhdsWithin_le_nhds

theorem cell_pos {N : ℕ} (hn : 0 < N) : 0 < cell N := by unfold cell; positivity

theorem cell_range : ∀ᶠ N in atTop, cell N ∈ Set.Ioc (0:ℝ) 1 := by
  filter_upwards [eventually_gt_atTop 0,cell_zero.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hu
  exact ⟨cell_pos hn,le_of_lt hu⟩

variable {P : ℕ → ℂ} {p : ℂ} {q : ℕ} {Y : ℝ}

theorem nested (hp : ‖p‖ < 1) (e : Tendsto P atTop (𝓝 p)) :
    ∀ᶠ N in atTop,
      dist (spot (cell N) (P N)) (shift (cell N) (P N)) + Real.sqrt (cell N) < outer (cell N) := by
  have u : Tendsto (fun N => outer (cell N)) atTop (𝓝 1) := by
    simpa only [outer,add_zero,Real.sqrt_one] using (cell_zero.const_add 1).sqrt
  have v := ((u.smul e).dist ((cell_zero.div u one_ne_zero).smul e)).add cell_zero.sqrt
  simp only [one_smul,zero_div,zero_smul,Real.sqrt_zero,add_zero,dist_zero_right] at v
  exact v.eventually_lt u hp

theorem response_at_rank (hp : ‖p‖ < 1) (e : Tendsto P atTop (𝓝 p))
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => response (P N) q Y (cell N)) atTop
      (𝓝 (-Multipole.window q Y p)) := by
  obtain ⟨C,d⟩ := move_bound (window_smooth q hy)
  have a := (response_limit p u hy).comp cell_limit
  have b : Tendsto (fun N => response (P N) q Y (cell N) - response p q Y (cell N))
      atTop (𝓝 0) := by
    have z := (tendsto_iff_norm_sub_tendsto_zero.mp e).const_mul C
    rw [mul_zero] at z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [cell_range,e.norm.eventually (gt_mem_nhds hp)] with N hN hP
    rw [response_eq _ _ hy,response_eq _ _ hy]
    exact d _ _ _ (le_of_lt hP) hp.le hN
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using b.add a

end
end Theory.Droplet.Flux
