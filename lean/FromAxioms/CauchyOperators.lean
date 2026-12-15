import FromAxioms.CausalCommutator
import FromAxioms.FieldPolynomials

/-!
# Realizing the equal-time brackets on a common polynomial domain

Use multiplication by the test vector for the field and a directional
derivation for its conjugate momentum. Smearing the causal commutator in
both spatial arguments reproduces the operator commutator on every
polynomial. No boundedness of the canonical operators is required.
-/

namespace FromAxioms.CauchyOperators
noncomputable section
open MeasureTheory GreenResponse CausalCommutator FieldPolynomials Complex
open scoped SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [(volume : Measure X).HasTemperateGrowth]

def test (f : 𝓢(X, ℝ)) : 𝓢(X, ℂ) := SchwartzMap.postcompCLM ofRealCLM f

def pair (g : 𝓢(X, ℝ)) : 𝓢(X, ℂ) →ₗ[ℂ] ℂ :=
  ((SchwartzMap.integralCLM ℂ volume).comp (SchwartzMap.smulLeftCLM ℂ (test g))).toLinearMap

theorem pairing (f g : 𝓢(X, ℝ)) :
    pair g (test f) = ∫ x, (g x : ℂ) * f x := by
  change SchwartzMap.integralCLM ℂ volume (SchwartzMap.smulLeftCLM ℂ (test g) (test f)) = _
  rw [SchwartzMap.integralCLM_apply, SchwartzMap.smulLeftCLM_apply (test g).hasTemperateGrowth]
  rfl

def Q (f : 𝓢(X, ℝ)) := field 0 (test f)
def P (ℏ : ℝ) (g : 𝓢(X, ℝ)) := field ((-I * ℏ) • pair g) 0

def bracket {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V) (p : V) :=
  a (b p) - b (a p)

variable (ℏ : ℝ) (f g : 𝓢(X, ℝ)) (p : FieldPolynomials.Poly 𝓢(X, ℂ))

omit [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [(volume : Measure X).HasTemperateGrowth] in
theorem qq : bracket (Q f) (Q g) p = 0 := by
  rw [bracket, Q, Q, FieldPolynomials.commutator]
  simp

theorem pp : bracket (P ℏ f) (P ℏ g) p = 0 := by
  rw [bracket, P, P, FieldPolynomials.commutator]
  simp

theorem qp :
    bracket (Q f) (P ℏ g) p = (I * ℏ * ∫ x, (g x : ℂ) * f x) • p := by
  rw [bracket, Q, P, FieldPolynomials.commutator, LinearMap.smul_apply, smul_eq_mul, pairing]
  simp [neg_mul]

variable {A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)} (R B : Green A)

/-- The source point y translates the separation test by y. -/
theorem smeared (t : ℝ) :
    bracket (Q f) (P ℏ g) p =
      (∫ y, (g y : ℂ) * fieldMomentum R B ℏ (SchwartzMap.compSubConstCLM ℝ (-y) f) t t) • p := by
  rw [qp, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [(equal_time R B ℏ _ t).2.2.1, SchwartzMap.compSubConstCLM_apply, zero_sub, neg_neg]
  ring

theorem reversed (t : ℝ) :
    bracket (P ℏ f) (Q g) p =
      (∫ y, (g y : ℂ) * momentumField R B ℏ (SchwartzMap.compSubConstCLM ℝ (-y) f) t t) • p := by
  rw [show bracket (P ℏ f) (Q g) p = -bracket (Q g) (P ℏ f) p by
    simp only [bracket, neg_sub], qp, ← neg_smul, ← integral_const_mul, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [(equal_time R B ℏ _ t).2.1, SchwartzMap.compSubConstCLM_apply, zero_sub, neg_neg]
  ring

end
end FromAxioms.CauchyOperators
