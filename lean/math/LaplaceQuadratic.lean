import math.LaplaceInterval

/-!
# Recovering quadratic growth from the full small-time limit

The lower test stops at the desired endpoint. The upper test is
one there. Both comparison integrals approach the same value.
-/
namespace Theory.LaplaceCount
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassUV

variable {F G : ℝ → ℝ} {μ : Measure ℝ} {a b t x : ℝ}

theorem count_limit (r : LaplaceTests.Represents F μ) (p : 0 < a)
    (h : Tendsto (fun t => t^2 * F t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t^2 * μ.real (Iic (1/t))) (𝓝[>] 0) (𝓝 (a/2)) := by
  have c : Tendsto (fun x : ℝ => a*(x^2/2)) (𝓝 1) (𝓝 (a/2)) := by
    simpa [div_eq_mul_inv] using (show Continuous (fun x : ℝ => a*(x^2/2)) by fun_prop).tendsto 1
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨fun b w => ?_,fun b w => ?_⟩
  · have l : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x ∧ x < 1 ∧ b < a*(x^2/2) := by
      exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
        ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (c.eventually
          (lt_mem_nhds w))))
    obtain ⟨x,v,z,o⟩ := l.exists
    have e := o.trans_le (mul_le_mul_of_nonneg_left (model_bracket v z).1 p.le)
    filter_upwards [u,(heat_limit r p h (ramp_cont x 1)).eventually
      (lt_mem_nhds e)] with t q j
    exact lt_of_lt_of_le j (mul_le_mul_of_nonneg_left (bracket r q z).2 (sq_nonneg _))
  have l : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x ∧ a*(x^2/2) < b :=
    (show ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (c.eventually
      (gt_mem_nhds w)))
  obtain ⟨x,z,o⟩ := l.exists
  have e := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (model_bracket zero_lt_one z).2 p.le) o
  filter_upwards [u,(heat_limit r p h (ramp_cont 1 x)).eventually
    (gt_mem_nhds e)] with t q j
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bracket r q z).1 (sq_nonneg _)) j

theorem quadratic (r : LaplaceTests.Represents F μ) (p : 0 < a)
    (h : Tendsto (fun t => t^2 * F t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun R => μ.real (Iic R)/R^2) atTop (𝓝 (a/2)) := by
  simpa only [Function.comp_def,one_div,inv_inv,inv_pow,div_eq_mul_inv,mul_comm,mul_one,one_mul]
    using (count_limit r p h).comp tendsto_inv_atTop_nhdsGT_zero

end
end Theory.LaplaceCount
