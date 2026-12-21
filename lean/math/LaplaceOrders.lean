import math.LaplaceStrict

/-!
# Strict complete monotonicity after translating the threshold

Once every upper tail carries weight, every signed derivative is
strictly positive. This remains true after translating the threshold
to zero.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

theorem Represents.iterated (r : Represents F μ) (k : ℕ) (p : 0 < t) :
    iteratedDeriv k F t = (-1:ℝ)^k*average μ k t := by
  induction k generalizing t with
  | zero => simp only [iteratedDeriv_zero,pow_zero,average,one_mul,r.value t p]
  | succ k ih =>
    have e : iteratedDeriv k F =ᶠ[𝓝 t] fun s => (-1:ℝ)^k*average μ k s := by
      filter_upwards [lt_mem_nhds p] with _ q using ih q
    rw [iteratedDeriv_succ,(((r.differentiate k p).const_mul ((-1:ℝ)^k)).congr_of_eventuallyEq e).deriv]
    ring

theorem Tails.strict (u : Tails μ) (r : Represents F μ) (k : ℕ) (p : 0 < t) :
    0 < (-1:ℝ)^k * iteratedDeriv k F t := by
  rw [r.iterated k p,← mul_assoc,← mul_pow]
  simpa using u.moment_pos r k p

theorem Represents.translate (r : Represents F μ) (h : ∀ᵐ x ∂μ, a ≤ x) :
    Represents (fun t => exp (a*t)*F t) (μ.map (fun x => x-a)) := by
  have c : Measurable (fun x : ℝ => x-a) := by fun_prop
  have e (t x : ℝ) : exp (-t*(x-a)) = exp (a*t)*exp (-t*x) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨?_,fun t p => ?_,fun t p => ?_⟩
  · rw [ae_map_iff c.aemeasurable measurableSet_Ici]
    exact h.mono fun _ v => sub_nonneg.mpr v
  · rw [integrable_map_measure (by fun_prop) c.aemeasurable]
    simp only [Function.comp_def,e]
    exact (r.finite _ p).const_mul _
  rw [integral_map c.aemeasurable (by fun_prop)]
  simp only [e,integral_const_mul,r.value _ p]

theorem Tails.translate (u : Tails μ) (a : ℝ) : Tails (μ.map fun x => x-a) := by
  intro b
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  refine (u (b+a)).trans_le (measure_mono ?_)
  intro x v
  exact mem_Ioi.mpr (lt_sub_iff_add_lt.mpr (mem_Ioi.mp v))

theorem Tails.adjusted (u : Tails μ) (r : Represents F μ) (h : ∀ᵐ x ∂μ, a ≤ x)
    (k : ℕ) (p : 0 < t) :
    0 < (-1:ℝ)^k * iteratedDeriv k (fun t => exp (a*t)*F t) t :=
  (u.translate a).strict (r.translate h) k p

end
end Theory.LaplaceTests
