import math.D3Adjoint
import math.TraceWords

/-!
# Centered brane jumps

Use a binomial sum of a jump by j and k−j unit jumps. Its reverse
uses the adjoint jumps in reverse order. Both rules act on finite
brane diagrams and use only permutations, occupancies and N.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset MvPolynomial CompletedFock
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ}

def coef (N k j : ℕ) : ℂ := (k.choose j : ℂ) * (-(N:ℂ)⁻¹)^(k-j)

def create (N k : ℕ) : Module.End ℂ (Table N) :=
  ∑ j ∈ Finset.range (k+1), coef N k j • ((rise N 1)^(k-j) * rise N j)

def annihilate (N k : ℕ) : Module.End ℂ (Table N) :=
  ∑ j ∈ Finset.range (k+1), coef N k j • (fall N j * (fall N 1)^(k-j))

theorem binomial (N k : ℕ) :
    particlePower N k =
      ∑ j ∈ Finset.range (k+1), coef N k j • (power N 1 ^ (k-j) * power N j) := by
  have neg : -mean N = C (-(N:ℂ)⁻¹) * power N 1 := by simp [mean,power]
  simp only [particlePower,sub_eq_add_neg,neg,add_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,← sum_mul,coef,MvPolynomial.smul_eq_C_mul,mul_pow,map_mul,map_pow,map_natCast]
  change power N j * _ * _ = _
  ring

theorem repeated (d : ℕ) (x : Table N) :
    expand N ((rise N 1 ^ d) x) = power N 1 ^ d * expand N x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply,rise_formula,ih,← mul_assoc,← pow_succ']

theorem create_formula (k : ℕ) (x : Table N) :
    expand N (create N k x) = particlePower N k * expand N x := by
  rw [create,LinearMap.sum_apply,map_sum,binomial,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply,map_smul,Module.End.mul_apply,repeated,rise_formula,smul_mul_assoc,mul_assoc]

theorem reverse_many (d : ℕ) (x y : Table N) :
    ⟪embed (expand N ((rise N 1 ^ d) x)),embed (expand N y)⟫_ℂ =
    ⟪embed (expand N x),embed (expand N ((fall N 1 ^ d) y))⟫_ℂ := by
  induction d generalizing y with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply,rise_formula,Slater.adjoint,← fall_formula,ih,
      pow_succ,Module.End.mul_apply]

theorem reverse_pair (k : ℕ) (x y : Table N) :
    ⟪embed (expand N (create N k x)),embed (expand N y)⟫_ℂ =
      ⟪embed (expand N x),embed (expand N (annihilate N k y))⟫_ℂ := by
  rw [create,annihilate,LinearMap.sum_apply,LinearMap.sum_apply,
    map_sum,map_sum,map_sum,map_sum,sum_inner,inner_sum]
  apply sum_congr rfl
  intro j _
  simp only [LinearMap.smul_apply,Module.End.mul_apply,map_smul,inner_smul_left,inner_smul_right,
    reverse_many,rise_formula,Slater.adjoint,fall_formula]
  simp [coef]

end
end Theory.Giant.Sea
