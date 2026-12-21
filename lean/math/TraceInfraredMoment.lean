import math.AbelMixture

/-!
# The inverse fourth moment and the third time moment

A positive time shift controls the ultraviolet part of the measure.
Any positive spatial or temporal scale can be used.
-/
namespace Theory.TraceInfrared
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real LaplaceTests

variable {μ : Measure ℝ} {F L : ℝ → ℝ} {a b m s t : ℝ}

theorem positive (r : Represents L μ) (z : μ {0} = 0) : ∀ᵐ m ∂μ, 0 < m := by
  filter_upwards [r.support,compl_mem_ae_iff.mpr z] with m p e
  exact p.lt_of_ne (Ne.symm e)

theorem inverse (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) (q : 0 < b) :
    Integrable (fun m => (m^4)⁻¹ * exp (-b*m)) μ := by
  have j := h.integrable_indicator measurableSet_Ioc
  refine (j.add (r.finite _ q)).mono' (by fun_prop) ?_
  filter_upwards [positive r z] with m p
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
  by_cases e : m ≤ 1
  · rw [indicator_of_mem (show m ∈ Ioc 0 1 from ⟨p,e⟩)]
    exact (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) p.le))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
  rw [indicator_of_notMem (show m ∉ Ioc 0 1 from fun l => e l.2),zero_add]
  exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_ge e)))

def slice (a b : ℝ) (x : ℝ × ℝ) := (max x.2 0)^3 * exp (-(a*x.2+b)*x.1)

theorem slice_nonneg (a b : ℝ) (x : ℝ × ℝ) : 0 ≤ slice a b x := by
  unfold slice
  positivity

theorem slice_moment (p : 0 < m) (q : 0 < a) (b : ℝ) :
    IntegrableOn (fun t => slice a b (m,t)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), slice a b (m,t)) = 6*(a^4)⁻¹*((m^4)⁻¹ * exp (-b*m)) := by
  have k := mul_pos q p
  have i : IntegrableOn (fun t : ℝ => t^3 * exp (-(a*m*t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ) < ((3:ℕ):ℝ) by norm_num) (show (0:ℝ) < 1 from one_pos) k
  have w : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      t^3 * exp (-(a*m*t)) * exp (-b*m) = slice a b (m,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t j
    rw [slice,max_eq_left (mem_Ioi.mp j).le,mul_assoc,← exp_add]
    ring_nf
  refine ⟨(i.mul_const _).congr w,?_⟩
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < ((3:ℕ):ℝ)+1 by norm_num) k
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one] at e
  simp only [Real.rpow_natCast,one_div,inv_pow] at e
  rw [← integral_congr_ae w,integral_mul_const,e]
  norm_num [Nat.factorial,mul_pow]
  ring

theorem third (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) (p : 0 < a) (q : 0 < b) :
    IntegrableOn (fun t => t^3 * L (a*t+b)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), t^3 * L (a*t+b)) =
      6*(a^4)⁻¹ * ∫ m, (m^4)⁻¹ * exp (-b*m) ∂μ := by
  let := RadialTrace.sigma r
  have y := RadialTrace.swap (ν:=volume.restrict (Ioi (0:ℝ)))
    (show Measurable (slice a b) by unfold slice; fun_prop)
    (slice_nonneg a b) ((inverse r z h q).const_mul (6*(a^4)⁻¹))
    ((positive r z).mono fun _ v => slice_moment v p b)
  have w : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ m, slice a b (m,t) ∂μ) = t^3 * L (a*t+b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t j
    have u := mem_Ioi.mp j
    rw [r.value _ (by positivity),← integral_const_mul]
    simp only [slice,max_eq_left u.le]
  exact ⟨y.1.congr w,(integral_congr_ae w).symm.trans (y.2.trans (integral_const_mul _ _))⟩

end
end Theory.TraceInfrared
