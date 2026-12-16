import FromAxioms.OptimalCHSH
import FromAxioms.NoisyBell
import FromAxioms.Measurement

/-!
# The Horodecki criterion with explicit two-qubit observables

The correlation matrix has entries Re tr(ρ (σᵢ ⊗ σⱼ)).
The set of scores ranges over four independent unit spin directions.
-/
namespace FromAxioms.SpinCHSH
open Matrix OptimalCHSH NoisyBell
open scoped Kronecker RealInnerProductSpace
noncomputable section

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def axis : Fin 3 → Q := ![Qubit.σx,Qubit.σy,Qubit.σz]
def spin (a : V) := ∑ i, ((a i : ℝ) : ℂ) • axis i

theorem sharp (a : V) (ha : ‖a‖ = 1) :
    ∃ P : Bool → Q, Measurement.Projective P ∧ spin a = P true - P false := by
  have h : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have he := EuclideanSpace.real_norm_sq_eq a
    rw [ha] at he
    simpa [Fin.sum_univ_succ,add_assoc] using he.symm
  refine ⟨Measurement.binary (Qubit.ρ (a 0) (a 1) (a 2)),
    Measurement.binary_projective _ (Qubit.ρ_isHermitian _ _ _)
      ((Qubit.ρ_pure_iff _ _ _).mpr h),?_⟩
  simp [Measurement.binary,spin,axis,Fin.sum_univ_succ,Qubit.ρ]
  module

def correlation (X : Pair) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (X * (axis i ⊗ₖ axis j)).trace.re

def operator (X : Pair) : Corr := toEuclideanLin (correlation X)

def expect (X : Pair) (a b : V) := (X * (spin a ⊗ₖ spin b)).trace.re

theorem bilinear (X : Pair) (a b : V) :
    expect X a b = ⟪a,operator X b⟫ := by
  unfold expect spin
  rw [Locc.sum_kronecker]
  simp only [Locc.kronecker_sum,smul_kronecker,kronecker_smul,
    Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Finset.mul_sum,operator,toEuclideanLin,toLpLin_apply,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Pi.star_apply, star_trivial,
    correlation, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def chsh (X : Pair) (a c b d : V) :=
  expect X a b + expect X a d + expect X c b - expect X c d

theorem chsh_score (X : Pair) (a c b d : V) :
    chsh X a c b d = score (operator X) a c b d := by
  simp only [chsh,bilinear,OptimalCHSH.score,map_add,map_sub,inner_add_right,inner_sub_right]
  ring

def scores (X : Pair) : Set ℝ := {s | ∃ a c b d : V,
  ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ chsh X a c b d = s}

theorem maximum (X : Pair) : IsGreatest (scores X) (2 * radius (operator X)) := by
  constructor
  · obtain ⟨a,c,b,d,ha,hc,hb,hd,e⟩ := attained (operator X)
    exact ⟨a,c,b,d,ha,hc,hb,hd,(chsh_score X a c b d).trans e⟩
  · rintro _ ⟨a,c,b,d,ha,hc,hb,hd,rfl⟩
    rw [chsh_score]
    exact (le_abs_self _).trans (upper _ _ _ _ _ ha hc hb hd)

theorem noisy_matrix (v : ℝ) : correlation (state v) = (-v) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [correlation,of_apply,state,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_add,trace_smul,trace_kronecker,Locc.singlet_corr,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [axis,Qubit.σx,Qubit.σy,Qubit.σz,trace_fin_two,one_apply]

theorem noisy_singular {v : ℝ} (hv : 0 ≤ v) (i : Fin 3) :
    (operator (state v)).singularValues i.val = v := by
  rw [← length (operator (state v)) i]
  have e (x : V) : operator (state v) x = (-v) • x := by
    rw [operator,noisy_matrix,toEuclideanLin,toLpLin_apply,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [e,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hv,
    (basis (operator (state v))).orthonormal.1 i,mul_one]

theorem noisy_maximum {v : ℝ} (hv : 0 ≤ v) :
    2 * radius (operator (state v)) = 2 * √2 * v := by
  have h0 : (operator (state v)).singularValues 0 = v := noisy_singular hv 0
  have h1 : (operator (state v)).singularValues 1 = v := noisy_singular hv 1
  rw [radius,h0,h1,← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq hv]
  ring

theorem no_violation {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ 1 / √2)
    {a c b d : V} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    |chsh (state v) a c b d| ≤ 2 := by
  rw [chsh_score]
  have h := upper (operator (state v)) a c b d ha hc hb hd
  rw [noisy_maximum hv] at h
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

end
end FromAxioms.SpinCHSH
