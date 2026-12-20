import math.FluxSpacing

/-!
# Subleading errors in two adjacent ratios

When two signals have the same leading limit and differ first at
order N⁻², the relative coefficient of their ratio is a difference
of relative coefficients. No convergence rate is needed for the
common part, so this applies to rounded charges.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Filter Topology

structure Expansion (P T : ℕ → ℝ) (b c : ℝ) : Prop where
  main : Tendsto T atTop (𝓝 b)
  error : Tendsto (fun N : ℕ => (N:ℝ)^2 * (P N - T N)) atTop (𝓝 (b*c))

variable {P T S A B : ℕ → ℝ} {a b c d : ℝ}

theorem Expansion.limit (h : Expansion P T b c) : Tendsto P atTop (𝓝 b) := by
  have t := (h.error.mul (Sea.FiniteRank.spacing_limit.pow 2)).add h.main
  rw [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  field_simp
  ring

theorem Expansion.trans (h : Expansion P T b c) (g : Expansion T S b d) :
    Expansion P S b (c+d) := by
  refine ⟨g.main,?_⟩
  rw [mul_add]
  apply (h.error.add g.error).congr'
  filter_upwards with N
  ring

theorem Expansion.divide (h : Expansion P T b c) (g : Expansion A B a d) (p : a ≠ 0) :
    Expansion (P/A) (T/B) (b/a) (c-d) := by
  refine ⟨h.main.div g.main p,?_⟩
  have e := ((h.error.mul g.main).sub (h.main.mul g.error)).div
    (g.limit.mul g.main) (mul_ne_zero p p)
  rw [show (b*c*a-b*(a*d))/(a*a) = b/a*(c-d) by field_simp] at e
  apply e.congr'
  filter_upwards [g.limit.eventually_ne p,g.main.eventually_ne p] with N u v
  simp only [Pi.div_apply]
  field_simp
  ring

theorem gap_error {M R : ℕ → ℕ → ℝ} {C : ℕ → ℝ} {z : ℝ} {q : ℕ}
    (hz : 0 < z)
    (h : ∀ j ≥ q, Expansion (fun N => M N j) (fun N => R N j) (z^j) (C j)) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (gap (M N) q - gap (R N) q)) atTop
      (𝓝 (z * (C (q+2) - 2*C (q+1) + C q))) := by
  have d (j : ℕ) (b : q ≤ j) : Tendsto (fun N : ℕ => (N:ℝ)^2 *
      (ratio (M N) j - ratio (R N) j)) atTop (𝓝 (z * (C (j+1)-C j))) := by
    have r := ((h (j+1) (by omega)).divide (h j b) (by positivity)).error
    rw [pow_succ,mul_div_cancel_left₀ _ (by positivity : z^j ≠ 0)] at r
    exact r
  have s := (d (q+1) (by omega)).sub (d q le_rfl)
  rw [show z * (C (q+2) - 2*C (q+1) + C q) =
    z*(C (q+1+1)-C (q+1)) - z*(C (q+1)-C q) by ring]
  apply s.congr'
  filter_upwards with N
  rw [gap,gap]
  ring

end
end Theory.Giant.Comparison.Harmonics
