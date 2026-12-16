import FromAxioms.EuclideanGamma

/-!
# Numerators of the one-loop Euclidean inverse propagators

Strip e². In Feynman gauge the photon contraction sums over four
equal indices. The closed fermion loop has the minus sign.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def numerator (m : ℝ) (p : Four) : SpinMatrix :=
  (m:ℂ) • (1 : SpinMatrix) - I • sl p

theorem square (p : Four) : sl p * sl p = (pair p p : ℂ) • (1 : SpinMatrix) := by
  apply QED.eq_of_add_self_eq
  rw [cross,← add_smul,two_mul]

theorem euclidean_inverse (m : ℝ) (p : Four) :
    ((m:ℂ) • (1 : SpinMatrix) + I • sl p) * numerator m p =
      ((m^2+pair p p : ℝ) : ℂ) • (1 : SpinMatrix) := by
  rw [numerator,add_mul,mul_sub,mul_sub]
  simp only [smul_mul_smul_comm,mul_one,one_mul,square,Complex.I_mul_I,smul_smul,
    Complex.ofReal_add,Complex.ofReal_pow]
  module

theorem sandwich (p : Four) (i : Fin 4) :
    γ i * sl p * γ i = (2*(p i : ℂ)) • γ i - sl p := by
  have h := congrArg (fun M => M * sl (unit i)) (cross (unit i) p)
  have hi : pair (unit i) (unit i) = 1 := by rw [pair_unit]; simp [unit]
  simp only [add_mul,mul_assoc (sl p),square,hi,Complex.ofReal_one,one_smul,
    Matrix.smul_mul,one_mul,mul_one] at h
  rw [pair_unit,sl_unit] at h
  exact eq_sub_of_add_eq h

theorem self_energy (p : Four) (m : ℝ) :
    (∑ i, γ i * numerator m p * γ i) =
      (4*(m:ℂ)) • (1 : SpinMatrix) + (2*I) • sl p := by
  have hi (i : Fin 4) : γ i * γ i = 1 := by
    apply QED.eq_of_add_self_eq
    rw [clifford,if_pos rfl,two_smul]
  simp only [numerator,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hi,
    sandwich,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.smul_sum]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum,← sl]
  module

def tensor (a b k l : Four) (M : ℝ) :=
  pair a k * pair b l + pair a l * pair b k - pair a b * (pair k l + M)

theorem vacuum_trace (a b k l : Four) (m : ℝ) :
    -trace (sl a * numerator m k * sl b * numerator m l) =
      ((4 * tensor a b k l (m^2) : ℝ) : ℂ) := by
  simp only [numerator,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,two_trace,odd_trace,four_trace,
    pair_comm k b,tensor]
  push_cast
  linear_combination (-4*((pair a k : ℂ)*pair b l - (pair a b : ℂ)*pair k l +
    (pair a l : ℂ)*pair b k)) * Complex.I_sq


end
end FromAxioms.QEDLoop
