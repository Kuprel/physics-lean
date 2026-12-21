import math.RadialShellBrackets

/-!
# An atom test valid even at zero mass

Ratios of single shells at ordered masses decrease with time. The
higher mass disappears in the limit, allowing the entire continuum
to be handled by one integrable bound.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem quotient_anti (h : 0 ≤ m) (v : m ≤ a) (p : 0 < s) (q : s ≤ t) :
    kernel 2 t a/kernel 2 t m ≤ kernel 2 s a/kernel 2 s m :=
  upper_reading (A:=particle a (h.trans v)) (kernel_limit 2 (h.trans v)) h
    (v.trans_eq (particle_rate (h.trans v)).symm) p q

theorem quotient_zero (h : 0 ≤ m) (v : m < a) :
    Tendsto (fun t => kernel 2 t a/kernel 2 t m) atTop (𝓝 0) := by
  have b := h.trans_lt v
  let C := exp a * kernel 2 1 a
  refine tendsto_order.mpr ⟨fun _ w => ?_,fun ε w => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with _ _
    exact w.trans_le (div_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))
  have j := (particle m h).lower_exponential ((particle_rate h).trans_lt v) (C/ε)
  filter_upwards [j,eventually_ge_atTop 1] with t k p
  have q := zero_lt_one.trans_le p
  rw [div_lt_iff₀ (kernel_pos _ q h)]
  have f : kernel 2 t a ≤ C*exp (-a*t) :=
    (particle a b.le).exponential b (particle_rate b.le).ge p
  apply f.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ w] at k
  exact k.trans_eq (mul_comm _ _)

theorem quotient_limit (h : 0 ≤ m) (v : m ≤ a) :
    Tendsto (fun t => kernel 2 t a/kernel 2 t m) atTop
      (𝓝 (({m}:Set ℝ).indicator (fun _ => (1:ℝ)) a)) := by
  rcases v.eq_or_lt with rfl|u
  · rw [indicator_of_mem (mem_singleton _)]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t q using (div_self (kernel_pos _ q h).ne').symm
  rw [indicator_of_notMem (show a ∉ ({m}:Set ℝ) from u.ne')]
  exact quotient_zero h u

theorem residue (d : MassUV.Law F μ) (h : 0 ≤ m) (b : μ (Iio m) = 0) :
    Tendsto (fun t => total μ 2 t/kernel 2 t m) atTop (𝓝 (μ.real {m})) := by
  have w : (∫ a, ({m}:Set ℝ).indicator (fun _ => (1:ℝ)) a ∂μ) = μ.real {m} := by
    rw [integral_indicator (measurableSet_singleton _),integral_singleton,smul_eq_mul,mul_one]
  have j : ∀ᶠ t in atTop, AEStronglyMeasurable (fun a => kernel 2 t a/kernel 2 t m) μ :=
    (eventually_gt_atTop 0).mono fun t p => ((kernel_finite d 2 p).div_const _).aestronglyMeasurable
  rw [← w]
  have z := tendsto_integral_filter_of_dominated_convergence _ j
    ((eventually_ge_atTop 1).mono fun t p => (MassLaplace.supported.mp b).mono fun a v => by
      rw [Real.norm_of_nonneg (div_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))]
      exact quotient_anti h v zero_lt_one p)
    ((kernel_finite d 2 zero_lt_one).div_const (kernel 2 1 m))
    ((MassLaplace.supported.mp b).mono fun _ v => quotient_limit h v)
  exact z.congr fun t => integral_div _ _

end
end Theory.RadialShell
