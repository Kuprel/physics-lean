import FromAxioms.ForceVariance

/-!
# The position, momentum and kinetic operators in three dimensions

Use ℏ = 1. The operators preserve the Schwartz space. The scalar
products are those of L². Their symmetry follows by integration by parts.
-/
namespace FromAxioms.PacketOperators
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff


abbrev H := Lp ℂ 2 (volume : Measure Space)
def state := toLpCLM ℂ ℂ 2 (volume : Measure Space)
def bracket (f g : Packet) := inner ℂ (state f) (state g)
def e := EuclideanSpace.basisFun (Fin 3) ℝ
def X (j : Fin 3) (f : Packet) := smulLeftCLM ℂ (fun x : Space => (x j : ℂ)) f
def P (j : Fin 3) (f : Packet) := -Complex.I • (∂_{e j} f)
def kinetic (m : ℝ) (f : Packet) := (-(2 * (m : ℂ))⁻¹) • (Δ f)

theorem bracket_eq (f g : Packet) :
    bracket f g = ∫ x, conj (f x) * g x := by
  have h := inner_toL2_toL2_eq (H := Space) (V := ℂ) f g
  simp only [RCLike.inner_apply'] at h
  exact h

theorem X_apply (j : Fin 3) (f : Packet) (x : Space) :
    X j f x = x j * f x := by
  have hg : (fun x : Space => (x j : ℂ)).HasTemperateGrowth := by
    change Function.HasTemperateGrowth (Complex.ofRealCLM.comp (EuclideanSpace.proj j))
    fun_prop
  exact smulLeftCLM_apply_apply (F := ℂ) hg f x

theorem P_apply (j : Fin 3) (f : Packet) (x : Space) :
    P j f x = -Complex.I * (∂_{e j} f) x := rfl

def sesqui := (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem X_symm (j : Fin 3) (f g : Packet) :
    bracket (X j f) g = bracket f (X j g) := by
  rw [bracket_eq, bracket_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [X_apply, map_mul, Complex.conj_ofReal]
  ring

theorem skew (u : Space) (f g : Packet) :
    bracket f (∂_{u} g) = -bracket (∂_{u} f) g := by
  rw [bracket_eq, bracket_eq]
  exact integral_bilinear_lineDerivOp_right_eq_neg_left f g sesqui u

theorem P_symm (j : Fin 3) (f g : Packet) :
    bracket (P j f) g = bracket f (P j g) := by
  simp only [P, bracket, map_smul, inner_smul_left, inner_smul_right,
    map_neg, Complex.conj_I, neg_neg]
  rw [show inner ℂ (state f) (state (∂_{e j} g)) = _ from skew (e j) f g]
  simp [bracket]

theorem kinetic_symm (m : ℝ) (f g : Packet) :
    bracket (kinetic m f) g = bracket f (kinetic m g) := by
  have he : bracket f (Δ g) = bracket (Δ f) g := by
    rw [bracket_eq, bracket_eq]
    exact integral_bilinear_laplacian_right_eq_left f g sesqui
  simp only [kinetic, bracket, map_smul, inner_smul_left, inner_smul_right, map_neg,
    map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  exact congrArg (_ * ·) he.symm

end
end FromAxioms.PacketOperators
