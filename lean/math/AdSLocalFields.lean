import math.AdSPatch
import math.AdSKilling

/-!
# Evaluation of the two chiral Killing fields in the ingoing coordinates
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

open AdSKilling AdSSymmetry
open AdSBoundary (Field D value)
open BTZ (reciprocal)

def evalAt (p : Point) : Field →ₐ[ℝ] ℝ where
  toFun f := value f p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def sample (X : Vec Field) (p : Point) : Point := fun i => evalAt p (X i)

def quadratic (M : Alg) (u : ℝ) : ℝ := -M.val 0 1 - 2 * M.val 0 0 * u + M.val 1 0 * u^2
def slope (M : Alg) (u : ℝ) : ℝ := -M.val 0 0 + M.val 1 0 * u

theorem eval_w (p : Point) (a : ℝ) : evalAt p (w a) = p 0 + a * p 2 := rfl

theorem eval_reciprocal (p : Point) : evalAt p reciprocal = (radial p)⁻¹ := by
  change Real.exp (-1 * p 1) = _
  rw [neg_one_mul,Real.exp_neg]
  rfl

theorem eval_const (p : Point) (a : ℝ) : evalAt p (C a) = a := rfl

theorem eval_projective (p : Point) (a : ℝ) (M : Alg) :
    evalAt p (projective a M) = quadratic M (p 0 + a * p 2) := by
  simp only [projective,quad,map_add (evalAt p),map_mul (evalAt p),map_pow (evalAt p),
    eval_w,eval_const,quadratic]
  ring

theorem eval_first (p : Point) (a : ℝ) (M : Alg) :
    evalAt p (D 0 (projective a M)) = 2 * slope M (p 0 + a * p 2) := by
  simp only [d_projective,map_add (evalAt p),map_mul (evalAt p),map_ofNat (evalAt p),
    eval_w,eval_const,slope]
  ring

theorem eval_second (p : Point) (a : ℝ) (M : Alg) :
    evalAt p (D 0 (D 0 (projective a M))) = 2 * M.val 1 0 := by
  rw [projective,dd_quad,map_mul,map_ofNat,eval_const]

theorem angular_deriv (a : ℝ) (M : Alg) :
    D 2 (projective a M) = a • D 0 (projective a M) :=
  (projective_quadratic a M).1.2

theorem angular_second (a : ℝ) (M : Alg) :
    D 2 (D 0 (projective a M)) = a • D 0 (D 0 (projective a M)) :=
  (chiral_deriv (projective_quadratic a M).1).2

theorem fields (p : Point) (M N : Alg) :
    let X := sample (killingVector M N) p
    let h := (radial p)⁻¹
    let a := slope M (plus p)
    let b := slope N (minus p)
    plus X = quadratic M (plus p) + h * (a-b) ∧
    minus X = quadratic N (minus p) - h * (a-b) ∧
    X 1 = -(a+b) - h * (M.val 1 0 + N.val 1 0) := by
  simp [plus,minus,sample,killingVector,vector,Derivation.map_smul,
    angular_deriv,angular_second,eval_reciprocal,eval_projective,eval_first,eval_second,
    sub_eq_add_neg]
  constructor <;> ring


end
end Theory.AdSGlobal
