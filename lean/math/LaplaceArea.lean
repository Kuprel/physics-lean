import math.MassReader
import math.LaplaceMeasure

/-!
# A quadratic counting law from damped mass readings

After damping by one time unit the reference density is y exp(−y).
Polynomial tests of exp(−y) recover the readings at integer multiples
of the original separation.
-/
namespace Theory.LaplaceCount
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassUV

variable {F G : ℝ → ℝ} {μ : Measure ℝ} {a b t x : ℝ}

def model : Reading :=
  sample (volume.restrict (Ioi 0)) (fun y => y*exp (-y)) (damp 1)
def heated (μ : Measure ℝ) (t : ℝ) : Reading := sample μ (damp t) (damp t)

theorem model_finite : IntegrableOn (fun y : ℝ => y*exp (-y)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1)

theorem model_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun y => y*exp (-y)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y p
  exact mul_nonneg (mem_Ioi.mp p).le (exp_pos _).le

theorem model_positive : Positive model :=
  positive_sample model_finite model_nonneg (by unfold damp; fun_prop) (damp_mem le_rfl one_pos)

theorem model_power (n : ℕ) :
    model (fun z => z^n) = (1/(n+1:ℝ))^2 := by
  have u (y : ℝ) : y*exp (-y)*damp 1 y^n = y*exp (-((n+1:ℝ)*y)) := by
    rw [damp,mul_assoc,← Real.exp_natCast_mul,← exp_add]
    congr 2
    ring
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < (1:ℕ)+1) (by positivity : 0 < (n+1:ℝ))
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one 1] at e
  simp only [model,sample,u]
  simp only [Real.rpow_natCast] at e
  norm_num at e
  simpa only [one_div,inv_pow] using e

theorem damp_range (r : LaplaceTests.Represents F μ) (q : 0 < t) :
    ∀ᵐ y ∂μ, damp t y ∈ Icc (0:ℝ) 1 := by
  filter_upwards [r.support] with y p
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.le) p)⟩

theorem heated_positive (r : LaplaceTests.Represents F μ) (q : 0 < t) :
    Positive (heated μ t) :=
  positive_sample (r.finite _ q) (ae_of_all _ fun _ => (exp_pos _).le)
    (by unfold damp; fun_prop) (damp_range r q)

theorem heated_power (r : LaplaceTests.Represents F μ) (q : 0 < t) (n : ℕ) :
    heated μ t (fun z => z^n) = F ((n+1:ℝ)*t) := by
  rw [heated,sample,r.value _ (by positivity)]
  apply integral_congr_ae
  filter_upwards with y
  rw [damp,← exp_natCast_mul,← exp_add]
  congr 1
  ring

theorem heat_limit (r : LaplaceTests.Represents F μ) (p : 0 < a)
    (h : Tendsto (fun t => t^2 * F t) (𝓝[>] 0) (𝓝 a)) (c : Continuous G) :
    Tendsto (fun t => t^2 * heated μ t G) (𝓝[>] 0) (𝓝 (a*model G)) := by
  refine transfer (A:=fun t f => t^2 * heated μ t f) (B:=fun f => a*model f) ?_
    (model_positive.scale p.le) ?_ c
  · filter_upwards [self_mem_nhdsWithin] with t q
    exact (heated_positive r q).scale (sq_nonneg _)
  intro n
  rw [model_power]
  have b : 0 < (n+1:ℝ) := by positivity
  have w : Tendsto (fun t => (n+1:ℝ)*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero b).ge
  refine ((h.comp w).mul_const ((1/(n+1:ℝ))^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t q
  rw [Function.comp_apply,heated_power r q n]
  field_simp

end
end Theory.LaplaceCount
