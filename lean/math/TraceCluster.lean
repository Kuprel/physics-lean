import math.TraceBounds

/-!
# Pointwise clustering from mixed approximations

At a fixed positive time, the mixed reading of two narrow bumps
converges even if one shrinks much more slowly. Positivity carries
the resulting uniform bound to all later times.
-/
namespace Theory.TraceHeat
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped SchwartzMap
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K : ℝ → X × X → ℝ} {m ε : ℝ}

theorem differences (b : Bounded (K 1)) (x : X) :
    Tendsto (fun p : ℕ × ℕ => reading K (probe x p.1 - probe x p.2) 1) atTop (𝓝 0) := by
  have w := sharp b x x
  have z := mixed b x x
  have f : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have s : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have d : Tendsto (fun p : ℕ × ℕ => (p.2,p.1)) atTop atTop := by
    conv_rhs => rw [← prod_atTop_atTop_eq]
    exact s.prodMk f
  have t := (((w.comp f).sub z).sub (z.comp d)).add (w.comp s)
  simp only [sub_self,zero_sub,neg_add_cancel] at t
  refine t.congr fun p => ?_
  exact (b.diff _ _).symm

theorem Data.approx (h : Data K m) (x : X) (e : 0 < ε) :
    ∃ N : ℕ, ∀ r ≥ 1, K r (x,x) ≤ 2 * reading K (probe x N) r + 2*ε := by
  obtain ⟨⟨a,b⟩,u⟩ := eventually_atTop.1
    ((differences (h.regular _ zero_lt_one) x).eventually_lt_const e)
  refine ⟨b,fun r hr => ?_⟩
  apply le_of_tendsto (sharp (h.regular _ (zero_lt_one.trans_le hr)) x x)
  filter_upwards [eventually_ge_atTop a] with n hn
  exact (h.compare (probe x n) (probe x b) hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (u (n,b) ⟨hn,le_rfl⟩).le (by norm_num)))

theorem Data.cluster (h : Data K m) (x : X) :
    Tendsto (fun r => K r (x,x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨N,a⟩ := h.approx x (show 0 < ε/5 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (h.vanishes (probe x N)).eventually_lt_const (show 0 < ε/5 by positivity)] with r hr z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.at_point x (zero_lt_one.trans_le hr))]
  linarith [a r hr]

end
end Theory.TraceHeat
