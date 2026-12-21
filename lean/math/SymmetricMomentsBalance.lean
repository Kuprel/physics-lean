import math.SymmetricMomentsTangent

/-!
# Balancing exponential moments by a translation

The geometric mean is the least average of the two exponentially
tilted masses as the origin varies. Only the two specified integrals
need be finite.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

structure Sample (μ : Measure Ω) (w X : Ω → ℝ) (t L R : ℝ) : Prop where
  left : Integrable (fun x => w x * exp (-(t * X x))) μ
  right : Integrable (fun x => w x * exp (t * X x)) μ
  low : (∫ x, w x * exp (-(t * X x)) ∂μ) = L
  high : (∫ x, w x * exp (t * X x) ∂μ) = R

def centered (w X : Ω → ℝ) (t z : ℝ) (x : Ω) := w x * cosh (t * (X x-z))

omit [MeasurableSpace Ω] in
theorem split (w X : Ω → ℝ) (t z : ℝ) (x : Ω) :
    centered w X t z x =
      exp (t*z)/2 * (w x*exp (-(t*X x))) + exp (-(t*z))/2 * (w x*exp (t*X x)) := by
  rw [centered,cosh_eq,mul_sub,neg_sub,sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add]
  ring

theorem Sample.finite (s : Sample μ w X t L R) (z : ℝ) : Integrable (centered w X t z) μ := by
  rw [funext (split w X t z)]
  exact (s.left.const_mul _).add (s.right.const_mul _)

theorem Sample.value (s : Sample μ w X t L R) (z : ℝ) :
    (∫ x, centered w X t z x ∂μ) = (exp (t*z)*L + exp (-(t*z))*R)/2 := by
  rw [funext (split w X t z),integral_add (s.left.const_mul _) (s.right.const_mul _),
    integral_const_mul,integral_const_mul,s.low,s.high]
  ring

theorem Sample.lower (s : Sample μ w X t L R) (l : 0 < L) (r : 0 < R) (z : ℝ) :
    √(L*R) ≤ ∫ x, centered w X t z x ∂μ := by
  rw [s.value,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have e : exp (t*z) * exp (-(t*z)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [sq_nonneg (exp (t*z)*L-exp (-(t*z))*R),congrArg (· * (L*R)) e]

theorem Sample.attain (s : Sample μ w X t L R) (p : 0 < t) (l : 0 < L) (r : 0 < R) :
    ∃ z, (∫ x, centered w X t z x ∂μ) = √(L*R) := by
  let v := √(L*R)
  have hv : 0 < v := by unfold v; positivity
  have eq : v^2 = L*R := sq_sqrt (by positivity)
  refine ⟨log (v/L)/t,?_⟩
  rw [s.value,mul_div_cancel₀ _ p.ne',exp_neg,exp_log (div_pos hv l),div_mul_cancel₀ _ l.ne']
  change (v + (v/L)⁻¹ * R)/2 = v
  field_simp
  linarith only [eq]

end
end Theory.SymmetricMoments
