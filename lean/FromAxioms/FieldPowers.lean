import FromAxioms.VacuumWick

/-!
# Powers of a real field observable on the polynomial vacuum
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock
open scoped NNReal

variable {M : Type*} [Fintype M] (a : M → ℂ)

def iterateVac (n : ℕ) := (phi a ^ n) (1 : Fock M)
def scalarMoment (n : ℕ) := ⟪embed (1 : Fock M),embed (iterateVac a n)⟫_ℂ
def var : ℝ≥0 := ‖embed (iterateVac a 1)‖₊ ^ 2

theorem nextVac (n : ℕ) : iterateVac a (n+1) = phi a (iterateVac a n) := by
  rw [iterateVac,pow_succ']
  rfl

theorem lowerPower (n : ℕ) :
    down a (iterateVac a (n+1)) = ((n+1:ℂ) * cov a a) • iterateVac a n := by
  induction n with
  | zero =>
    rw [nextVac,step_down,show iterateVac a 0 = 1 by rfl,down_vac,map_zero,add_zero]
    simp
  | succ n ih =>
    rw [nextVac,step_down,ih,map_smul,← nextVac,← add_smul]
    push_cast
    congr 1
    ring

theorem sum_moment (n k : ℕ) :
    ⟪embed (iterateVac a n),embed (iterateVac a k)⟫_ℂ = scalarMoment a (n+k) := by
  induction n generalizing k with
  | zero => rw [zero_add]; rfl
  | succ n ih =>
    rw [nextVac,symmetric,← nextVac,ih]
    congr 1
    omega

theorem zeroth : scalarMoment a 0 = 1 := normalized

theorem remove_first (n : ℕ) : scalarMoment a (n+1) =
    ⟪embed (1 : Fock M),embed (down a (iterateVac a n))⟫_ℂ := by
  rw [scalarMoment,nextVac,phi,LinearMap.add_apply,map_add,inner_add_right]
  have he := congrArg (starRingEnd ℂ) (adjoint a (iterateVac a n) 1)
  rw [inner_conj_symm,inner_conj_symm,down_vac,map_zero,inner_zero_left] at he
  rw [he,zero_add]

theorem scalar_step (n : ℕ) : scalarMoment a (n+2) =
    ((n:ℂ)+1) * cov a a * scalarMoment a n := by
  rw [remove_first,lowerPower,map_smul,inner_smul_right]
  rfl

theorem odd_moment (n : ℕ) : scalarMoment a (2*n+1) = 0 := by
  induction n with
  | zero =>
    rw [remove_first,show iterateVac a (2*0) = 1 by rfl,down_vac,map_zero,inner_zero_right]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,scalar_step,ih,mul_zero]

theorem norm_moment (n : ℕ) :
    (‖embed (iterateVac a n)‖ : ℂ)^2 = scalarMoment a (2*n) := by
  rw [two_mul,← sum_moment,inner_self_eq_norm_sq_to_K]
  rfl

theorem var_eq : ((var a : ℝ) : ℂ) = cov a a := by
  rw [var,NNReal.coe_pow,coe_nnnorm,Complex.ofReal_pow,norm_moment]
  norm_num [scalar_step,zeroth]

theorem norm_step (n : ℕ) : ‖embed (iterateVac a (n+1))‖^2 =
    (2*(n:ℝ)+1) * (var a : ℝ) * ‖embed (iterateVac a n)‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [norm_moment,norm_moment,Nat.mul_succ,scalar_step,var_eq]
  push_cast
  rfl


end
end FromAxioms.FreeField
