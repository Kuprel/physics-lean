import math.D3ProjectionRate

/-!
# The last projection terms beat every fixed exponential

At positive limiting charge density, compare the rank with the
charge before applying the factorial bound on the last term.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {K : ℕ → ℕ} {a : ℝ}

theorem top_exponential (g : Tendsto K atTop atTop) (p : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (c : ℝ) :
    Tendsto (fun N : ℕ => Real.exp (c*N) * topTerm N (K N)) atTop (𝓝 0) := by
  let C := (c+1)/a
  have d : c < C*a := by unfold C; rw [div_mul_cancel₀ _ p.ne']; linarith
  have t := (Real.summable_pow_div_factorial (Real.exp C * 2)).tendsto_atTop_zero.comp g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [eventually_gt_atTop 0,
    (e.const_mul C).eventually (lt_mem_nhds d)] with N hn h
  have b : c*N < (K N:ℝ)*C := by
    change c < C * ((K N:ℝ)/N) at h
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm C] at h
    exact h
  simp only [Function.comp_apply,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow,← Real.exp_natCast_mul,mul_div_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr b.le) (top_bound hn _) (norm_nonneg _) (Real.exp_pos _).le

theorem retained_exponential (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (p : 0 < a) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (c : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => Real.exp (c*N) *
      ((1+(N:ℝ)⁻¹)^q * retained N (K N-q) - retained N (K N))) atTop (𝓝 0) := by
  induction q with
  | zero => simp
  | succ r ih =>
    have t := (geometric_limit r).mul
      (top_exponential (lower_charge g r) p (lower_density g e r) c)
    rw [mul_zero] at t
    have d := ih.sub t
    rw [sub_zero] at d
    apply d.congr'
    filter_upwards [h,g.eventually (eventually_gt_atTop r)] with N hn b
    have step := retained_step (N := N) (k := K N - (r+1)) (by omega)
    rw [show K N - (r+1) + 1 = K N-r by omega] at step
    rw [step,pow_succ]
    ring

theorem projection_exponential (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (p : 0 < a) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (c : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => Real.exp (c*N) * (correction N (K N) q - 1)) atTop (𝓝 0) := by
  have t := (retained_exponential h g p e c q).div (growing h g e) (Real.exp_pos _).ne'
  rw [zero_div] at t
  apply t.congr'
  filter_upwards [h,g.eventually (eventually_ge_atTop 2)] with N hn b
  have u := ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 1/3) (third b hn))
  simp only [Pi.div_apply]
  rw [correction,mul_div_assoc,sub_div,div_self u]

end
end Theory.Giant.Sea.FiniteRank
