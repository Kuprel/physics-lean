import FromAxioms.ElectronTensor

/-!
# Interference of the two massive electron diagrams

Contract the two photon metrics in the single trace. Terms with
two masses require all six pairings of external momenta.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

theorem wrap_add (A B : SpinMatrix) : wrap (A+B) = wrap A + wrap B := by
  simp only [wrap,mul_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem wrap_smul (z : ℂ) (A : SpinMatrix) : wrap (z • A) = z • wrap A := by
  simp only [wrap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_comm z]

theorem wrap_legs (a d : Four) (m : ℂ) (j : Fin 4) :
    wrap (leg a m * γ j * leg d m) =
      (-2:ℂ) • (G d * γ j * G a) +
      (4*m*(g (unit j) a + g (unit j) d)) • (1:SpinMatrix) +
      (-2*m^2) • γ j := by
  simp only [leg,γ,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,
    wrap_add,wrap_smul,wrap_three,wrap_two,wrap_one,sym a (unit j)]
  module

def interference (a b c d : Four) (m : ℂ) :=
  ∑ j, sign j * ∑ i, sign i *
    trace (leg c m * (γ i * (leg a m * γ j * leg d m) * γ i) * (leg b m * γ j))

theorem trace_series (A M : SpinMatrix) : (∑ i, sign i * trace (A * (γ i * M * γ i))) =
    trace (A * wrap M) := by simpa using trace_wrap_pair A M 1

theorem linear_series (A : SpinMatrix) (p : Four) :
    (∑ j, sign j * g (unit j) p * trace (A * γ j)) = trace (A * G p) := by
  conv_rhs => rw [← resolve p]
  simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]

theorem contract_cross (a b c d : Four) (m : ℂ) :
    interference a b c d m =
      -2 * trace ((leg c m * G d) * wrap (G a * leg b m)) +
      4*m * (trace (leg c m * leg b m * G a) + trace (leg c m * leg b m * G d)) +
      (-2*m^2) * trace (leg c m * wrap (leg b m)) := by
  rw [interference,← trace_series,← trace_series,← linear_series,← linear_series]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,trace_wrap_pair,wrap_legs]
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,mul_one,
    trace_smul,trace_add,smul_eq_mul,mul_assoc]
  ring

theorem trace_single (a : Four) : trace (G a) = 0 := by
  rw [G,trace_smul,QED.slash_trace,smul_zero]

theorem interference_value (a b c d : Four) (m : ℂ) :
    interference a b c d m =
      -32*g a b*g c d + 16*m^2*(g a b + g c d + g a d + g c b + g c a + g d b)
        - 32*m^4 := by
  rw [contract_cross]
  simp only [leg,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    wrap_add,wrap_smul,wrap_two,wrap_one,wrap_id,trace_smul,trace_add,smul_eq_mul,
    trace_three,trace_two,trace_single,trace_one,Fintype.card_fin,sym d a,sym b a,sym b d]
  ring


end
end FromAxioms.LeptonScattering
