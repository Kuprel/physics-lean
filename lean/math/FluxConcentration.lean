import math.FluxCutoff

/-!
# The nesting cutoff at fixed positive charge density

The removed fraction is bounded by a geometric sequence with an
exponent growing linearly in N. Its effect on a ratio of monomial
masses is smaller than every fixed power of the inverse rank.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {M : ℕ → ℕ} {b : ℝ}

theorem geometric_tail (b₁ : b < 1)
    (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop, 1 - share N (M N) ≤
      ((3+b)/4) ^ ⌊((1-b)/2)*N⌋₊ := by
  let d := (1-b)/2
  let J (N : ℕ) := ⌊d*N⌋₊
  have hd : 0 < d := by unfold d; linarith
  have j : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 d) :=
    (tendsto_nat_floor_mul_div_atTop hd.le).comp tendsto_natCast_atTop_atTop
  have t := (e.add j).div (cap_limit.pow 2) (by norm_num)
  rw [one_pow,div_one] at t
  filter_upwards [t.eventually (gt_mem_nhds (by unfold d; linarith : b+d < (3+b)/4)),
    eventually_gt_atTop 0] with N w hn
  apply (tail_bound hn (M N) (J N)).trans
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [cutoff_sq hn,Nat.cast_add,← div_div,add_div]
  exact le_of_lt w

theorem share_rate (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (1 - share N (M N))) atTop (𝓝 0) := by
  let d := (1-b)/2
  let J (N : ℕ) := ⌊d*N⌋₊
  have hd : 0 < d := by unfold d; linarith
  have g : Tendsto J atTop atTop := tendsto_nat_floor_mul_atTop d hd
  have j : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 d) :=
    (tendsto_nat_floor_mul_div_atTop hd.le).comp tendsto_natCast_atTop_atTop
  have v := ((j.inv₀ hd.ne').pow r).mul
    ((tendsto_pow_const_mul_const_pow_of_lt_one r
      (by linarith : 0 ≤ (3+b)/4) (by linarith)).comp g)
  rw [mul_zero] at v
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (by positivity)
    (sub_nonneg.mpr (share_le _ _))) ?_ v
  filter_upwards [geometric_tail b₁ e,g.eventually (eventually_gt_atTop 0)] with N a h
  apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
  simp only [Function.comp_apply,inv_div,div_pow]
  have t : (J N:ℝ)^r ≠ 0 := by positivity
  rw [← mul_assoc,div_mul_cancel₀ _ t]

theorem share_limit (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) :
    Tendsto (fun N => share N (M N)) atTop (𝓝 1) := by
  simpa only [pow_zero,one_mul,sub_sub_cancel,sub_zero] using
    (share_rate b₀ b₁ e 0).const_sub 1

theorem ratio_rate (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (q r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (share N (M N + q) / share N (M N) - 1))
      atTop (𝓝 0) := by
  have k : Tendsto (fun N : ℕ => (q:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have f : Tendsto (fun N => ((M N+q:ℕ):ℝ)/N) atTop (𝓝 b) := by
    simpa only [Nat.cast_add,add_div,add_zero] using e.add k
  have t := ((share_rate b₀ b₁ e r).sub (share_rate b₀ b₁ f r)).div
    (share_limit b₀ b₁ e) one_ne_zero
  rw [sub_zero,zero_div] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have d := (share_pos hn (M N)).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

end
end Theory.Droplet.Flux.Position
