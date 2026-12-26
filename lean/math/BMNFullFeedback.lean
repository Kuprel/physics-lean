import math.BMNFullTail
import math.BMNFullAverage

/-!
# The full high-mode contribution to the ring energy equation
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Comparison Real Finset Filter Topology
variable {g : ℝ} {n : ℕ} {e : ℕ → ℝ}

theorem regular_eventually (hg : 0 < g) (hi : Isolated g n)
    (he : Tendsto e atTop (𝓝 (leading g n))) :
    ∀ᶠ J in atTop, Regular J g n (e J) := by
  obtain ⟨K,hK⟩ := high_modes hg n he
  have a : ∀ᶠ J in atTop, ∀ m ∈ range K, m ≠ n → bare J g m-e J ≠ 0 := by
    rw [eventually_all_finset]
    intro m _
    by_cases h : m = n
    · exact Eventually.of_forall fun _ d => (d h).elim
    exact (((bare_limit g m).sub he).eventually_ne
      (sub_ne_zero.mpr (hi m h))).mono fun _ d _ => d
  filter_upwards [hK,a] with J b c
  intro m hm u
  rcases lt_or_ge m K with k|k
  · exact c m (mem_range.mpr k) u
  exact (b m k hm).1

theorem fixed_residue (hi : Isolated g n) (he : Tendsto e atTop (𝓝 (leading g n))) (m : ℕ) :
    ∃ a, Tendsto (fun J => residue J g n (e J) m) atTop (𝓝 a) := by
  have c : Tendsto (fun J => cos (angle J m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto _).comp (angle_zero m)
  by_cases h : m = n
  · simp only [residue,channel,ite_eq_left h,zero_add]
    exact ⟨_,(c.pow 2).const_mul 4⟩
  simp only [residue,channel,ite_eq_right h]
  exact ⟨_,(((coupling_limit g m).pow 2).div ((bare_limit g m).sub he)
    (sub_ne_zero.mpr (hi m h))).add ((c.pow 2).const_mul 4)⟩

theorem feedback_limit (hg : 0 < g) (hi : Isolated g n)
    (he : Tendsto e atTop (𝓝 (leading g n))) :
    Tendsto (fun J => feedback J g n (e J)) atTop (𝓝 (-1)) := by
  obtain ⟨K,hK⟩ := high_modes hg n he
  have h := vanishing_average K (fixed_residue hi he)
    ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (64*π^2/g))
    (fun i => by positivity)
    (hK.mono fun _ h m hm hu => (h m hm hu).2)
  have a := h.sub weight_limit
  rw [zero_sub] at a
  apply a.congr'
  refine Eventually.of_forall fun J => ?_
  simp only [residue,sum_add_distrib,← mul_sum,feedback]
  ring

theorem denominator_nonzero (hg : 0 < g) (hi : Isolated g n)
    (he : Tendsto e atTop (𝓝 (leading g n))) :
    ∀ᶠ J in atTop, 1 - feedback J g n (e J) ≠ 0 :=
  ((feedback_limit hg hi he).const_sub 1).eventually_ne (by norm_num)

end
end Theory.PlaneWave.FullTrace
