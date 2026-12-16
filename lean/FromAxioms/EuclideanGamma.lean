import FromAxioms.QEDScattering

/-!
# Euclidean continuation of the Dirac matrices

Multiply the timelike matrix by i. We compute traces and contractions
in four dimensions, without continuing the dimension of the spin space.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def factor (i : Fin 4) : ℂ := if i = 0 then I else 1
def γ (i : Fin 4) : SpinMatrix := factor i • Soft.gam i
def sl (p : Four) : SpinMatrix := ∑ i, (p i : ℂ) • γ i
def pair (p q : Four) : ℝ := ∑ i, p i * q i
def unit (i : Fin 4) : Four := Pi.single i 1

theorem clifford (i j : Fin 4) :
    γ i * γ j + γ j * γ i = if i = j then (2:ℂ) • (1 : SpinMatrix) else 0 := by
  rw [γ,γ,smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (factor j),← smul_add,
    Soft.gam_clifford,QED.real_smul_matrix,smul_smul]
  fin_cases i <;> fin_cases j <;> norm_num [factor,Forces.eta,Forces.sgn]

theorem sl_unit (i : Fin 4) : sl (unit i) = γ i := by simp [sl,unit,Pi.single_apply]
theorem pair_unit (p : Four) (i : Fin 4) : pair (unit i) p = p i := by
  simp [pair,unit,Pi.single_apply]
theorem pair_comm (p q : Four) : pair p q = pair q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cross (p q : Four) :
    sl p * sl q + sl q * sl p = (2*(pair p q : ℂ)) • (1 : SpinMatrix) := by
  have h (i j : Fin 4) : (p i : ℂ) • γ i * (q j : ℂ) • γ j +
      (q j : ℂ) • γ j * (p i : ℂ) • γ i =
      if i = j then (2*(p i : ℂ)*q j) • (1 : SpinMatrix) else 0 := by
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (q j : ℂ),← smul_add,clifford]
    split
    · rw [smul_smul]; congr 1; ring
    · rw [smul_zero]
  calc
    _ = ∑ i, ∑ j, ((p i : ℂ) • γ i * (q j : ℂ) • γ j +
        (q j : ℂ) • γ j * (p i : ℂ) • γ i) := by
      simp only [Finset.sum_add_distrib,sl,Finset.sum_mul_sum]
      congr 1
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.sum_smul,pair,
        Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]


def parity : SpinMatrix := Matrix.diagonal ![1,1,-1,-1]

theorem flip (p : Four) : sl p * parity = -(parity * sl p) := by
  have h (i : Fin 4) : γ i * parity = -(parity * γ i) := by
    rw [γ,Matrix.smul_mul,Matrix.mul_smul,← smul_neg]
    congr 1
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,parity]
  simp only [sl,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,h,smul_neg,
    Finset.sum_neg_distrib]

theorem odd_trace (a b c : Four) : trace (sl a * sl b * sl c) = 0 := by
  apply QED.trace_anti _ parity
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [parity]
  · rw [mul_assoc,flip,mul_neg,← mul_assoc, mul_assoc (sl a) (sl b) parity,flip,
      mul_neg,← mul_assoc (sl a) parity,flip]
    simp [mul_assoc]

theorem two_trace (a b : Four) : trace (sl a * sl b) = 4*(pair a b : ℂ) := by
  have h := congrArg trace (cross a b)
  rw [Matrix.trace_add,Matrix.trace_mul_comm (sl b),Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_one,Fintype.card_fin] at h
  linear_combination h / 2


theorem four_trace (a b c d : Four) :
    trace (sl a * sl b * sl c * sl d) =
      4 * ((pair a b : ℂ)*pair c d - (pair a c : ℂ)*pair b d +
        (pair a d : ℂ)*pair b c) := by
  have h₁ := congrArg (fun M => trace (M * sl c * sl d)) (cross a b)
  have h₂ := congrArg (fun M => trace (sl b * M * sl d)) (cross a c)
  have h₃ := congrArg (fun M => trace (sl b * sl c * M)) (cross a d)
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,← mul_assoc,two_trace] at h₁ h₂ h₃
  rw [Matrix.trace_mul_cycle _ (sl d) (sl a),← mul_assoc] at h₃
  linear_combination (h₁ - h₂ + h₃) / 2


end
end FromAxioms.QEDLoop
