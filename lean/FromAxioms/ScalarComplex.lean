import FromAxioms.ScalarAxioms

/-!
# Complex Schwartz tests for a Hermitian scalar field

Postcompose a test with the real and imaginary coordinate maps. Both
parts have support in the original support, and the field extends by
complex linearity on the same domain. Conjugating the test gives a
restriction of the Hilbert space adjoint.
-/
namespace FromAxioms.ScalarComplex
open BulkDistribution (Test Plane)
open ScalarAxioms (Field)
open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

abbrev Probe := SchwartzMap Plane ℂ
def realPart : Probe →L[ℝ] Test := SchwartzMap.postcompCLM reCLM
def imagPart : Probe →L[ℝ] Test := SchwartzMap.postcompCLM imCLM
def lift : Test →L[ℝ] Probe := SchwartzMap.postcompCLM ofRealCLM
def conjugate : Probe →L[ℝ] Probe := SchwartzMap.postcompCLM conjCLE.toContinuousLinearMap

theorem read (f : Probe) (x : Plane) : conjugate f x = conj (f x) := rfl

theorem components (z : ℂ) (f : Probe) :
    realPart (z • f) = z.re • realPart f - z.im • imagPart f ∧
    imagPart (z • f) = z.re • imagPart f + z.im • realPart f :=
  ⟨by ext x; exact mul_re z (f x),by ext x; exact mul_im z (f x)⟩

private theorem scale {V : Type*} [AddCommGroup V] [Module ℂ V] (z : ℂ) (a b : V) :
    z.re • a - z.im • b + I • (z.re • b + z.im • a) = z • (a + I • b) := by
  simp only [← Complex.coe_smul,smul_add,smul_smul]
  have m : z * I = z.re * I - z.im := by
    conv_lhs => rw [← re_add_im z]
    rw [add_mul,mul_assoc,I_mul_I,mul_neg_one,sub_eq_add_neg]
  rw [m]
  conv_rhs => lhs; rw [← re_add_im z]
  module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {D : Submodule ℂ E} (φ : Test →ₗ[ℝ] Module.End ℂ D)

def extend : Probe →ₗ[ℂ] Module.End ℂ D where
  toFun f := φ (realPart f) + I • φ (imagPart f)
  map_add' f g := by
    simp only [map_add,smul_add]
    abel
  map_smul' z f := by
    rw [(components z f).1,(components z f).2,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    exact scale z _ _

theorem restrict (f : Test) : extend φ (lift f) = φ f := by
  have e : realPart (lift f) = f := by ext x; rfl
  have d : imagPart (lift f) = 0 := by ext x; rfl
  change φ (realPart (lift f)) + I • φ (imagPart (lift f)) = _
  rw [e,d,map_zero,smul_zero,add_zero]

theorem apply (f : Probe) (x : D) :
    (extend φ f x).val = (φ (realPart f) x).val + I • (φ (imagPart f) x).val := rfl

def operator (f : Probe) : E →ₗ.[ℂ] E where
  domain := D
  toFun := D.subtype.comp (extend φ f)

def transform (g : PlanePoincare) (f : Probe) :=
  lift (g • realPart f) + I • lift (g • imagPart f)

theorem transform_apply (g : PlanePoincare) (f : Probe) (x : Plane) :
    transform g f x = f ((g⁻¹).event x) := by
  change (PlanePoincare.pull g (realPart f) x : ℂ) +
    I * (PlanePoincare.pull g (imagPart f) x : ℂ) = _
  rw [PlanePoincare.read,PlanePoincare.read,mul_comm]
  exact re_add_im _

variable [CompleteSpace E] {φ} {o : D} {U : PlanePoincare →* (E ≃ₗᵢ[ℂ] E)}
variable (h : Field o φ U)

include h in
theorem distribution (x : D) : Continuous (fun f => (extend φ f x).val) := by
  simp_rw [apply]
  exact ((h.distribution x).comp realPart.continuous).add
    (continuous_const.smul ((h.distribution x).comp imagPart.continuous))

include h in
theorem covariance (g : PlanePoincare) (x : D) : ∃ y : D, U g x.val = y.val ∧
    ∀ f, U g (extend φ f x).val = (extend φ (transform g f) y).val := by
  obtain ⟨y,a,b⟩ := h.covariance g x
  refine ⟨y,a,fun f => ?_⟩
  rw [apply,map_add,map_smul,b,b,transform,map_add,map_smul (extend φ) I,restrict,restrict]
  rfl

include h in
theorem adjoint (f : Probe) : operator φ f ≤ (operator φ (conjugate f)).adjoint := by
  have a : realPart (conjugate f) = realPart f := by ext x; exact conj_re _
  have b : imagPart (conjugate f) = -imagPart f := by ext x; exact conj_im _
  have e : (operator φ f).IsFormalAdjoint (operator φ (conjugate f)) := by
    change ∀ x y : D, ⟪(extend φ f x).val,y.val⟫_ℂ =
      ⟪x.val,(extend φ (conjugate f) y).val⟫_ℂ
    intro x y
    rw [apply,apply,a,b,map_neg,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,h.symmetric,h.symmetric,conj_I]
    change _ = _ + I * ⟪x.val,-(φ (imagPart f) y).val⟫_ℂ
    rw [inner_neg_right,mul_neg,neg_mul]
  exact e.symm.le_adjoint h.dense

include h in
theorem closable (f : Probe) : (operator φ f).IsClosable :=
  (LinearPMap.adjoint_isClosed (T := operator φ (conjugate f)) h.dense).isClosable.leIsClosable
    (adjoint h f)

theorem support (f : Probe) (L : ℂ →L[ℝ] ℝ) :
    tsupport ⇑(f.postcompCLM L) ⊆ tsupport ⇑f := by
  apply closure_mono
  intro x b a
  exact b (show L (f x) = 0 by rw [show f x = 0 from a,map_zero])

include h in
theorem locality (f g : Probe)
    (p : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, PlaneSeparation.spacelike x y) :
    Commute (extend φ f) (extend φ g) := by
  have e (L K : ℂ →L[ℝ] ℝ) := h.local_commutation (f.postcompCLM L) (g.postcompCLM K)
    (fun x a y b => p x (support f L a) y (support g K b))
  exact ((e reCLM reCLM).add_right ((e reCLM imCLM).smul_right I)).add_left
    (((e imCLM reCLM).add_right ((e imCLM imCLM).smul_right I)).smul_left I)

end
end FromAxioms.ScalarComplex
