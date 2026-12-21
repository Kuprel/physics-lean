import math.LaplaceMeasure

/-!
# Weighting a positive Laplace measure by a nonnegative density

A linear density on the positive axis corresponds to the inverse
square of time in the transformed equation.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

def weighted (μ : Measure ℝ) (w : ℝ → ℝ) := μ.withDensity fun x => ENNReal.ofReal (w x)

theorem weighting {w : ℝ → ℝ} (h : ∀ᵐ x ∂μ, 0 ≤ x) (c : Measurable w)
    (p : ∀ᵐ x ∂μ, 0 ≤ w x)
    (j : ∀ t, 0 < t → Integrable (fun x => w x * exp (-t*x)) μ)
    (e : ∀ t, 0 < t → F t = ∫ x, w x * exp (-t*x) ∂μ) :
    Represents F (weighted μ w) := by
  have b : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have d (t : ℝ) : (fun x => w x * exp (-t*x)) =ᵐ[μ]
      (fun x => (ENNReal.ofReal (w x)).toReal • exp (-t*x)) := by
    filter_upwards [p] with x q
    rw [ENNReal.toReal_ofReal q,smul_eq_mul]
  refine ⟨(ae_withDensity_iff c.ennreal_ofReal).mpr (h.mono fun _ u _ => u),fun t u => ?_,fun t u => ?_⟩
  · rw [weighted,integrable_withDensity_iff_integrable_smul' c.ennreal_ofReal b]
    exact (j _ u).congr (d t)
  rw [weighted,integral_withDensity_eq_integral_toReal_smul c.ennreal_ofReal b,e t u]
  exact integral_congr_ae (d t)

def linear (c : ℝ) := weighted (volume.restrict (Ioi 0)) (fun x => c*x)

theorem linear_transform (p : 0 ≤ a) :
    Represents (fun t => a/t^2) (linear a) := by
  have v : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => (mem_Ioi.mp h).le
  refine weighting v (by fun_prop) (v.mono fun _ h => mul_nonneg p h)
    (fun t q => ?_) (fun t q => ?_)
  · have u := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
      (by norm_num : (0:ℝ) < 1) q
    simpa [mul_assoc] using u.const_mul a
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < (1:ℕ)+1) q
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one 1] at e
  simp only [Real.rpow_natCast] at e
  norm_num at e
  simp only [mul_assoc,integral_const_mul]
  rw [show (fun x => x*exp (-t*x)) = (fun x => x*exp (-(t*x))) by simp [neg_mul],e,div_eq_mul_inv]

end
end Theory.LaplaceTests
