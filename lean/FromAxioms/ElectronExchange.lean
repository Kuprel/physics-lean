import FromAxioms.LeptonContraction

/-!
# Identical electrons and the crossed spin trace

The two normalized antisymmetric external states give four terms.
Simultaneous relabelling of both fermion lines pairs them. The
interference closes a single trace through all four spin sums.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

def direct (prop : ℂ) (a b c d : Spinor) :=
  prop * ∑ i, sign i * sandwich a c (γ i) * sandwich b d (γ i)

def antisym (t u : ℂ) (a b c d : Spinor) :=
  (direct t a b c d - direct u a b d c - direct u b a c d + direct t b a d c)/2

theorem relabel (t : ℂ) (a b c d : Spinor) : direct t b a d c = direct t a b c d := by
  unfold direct
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exchange_sign (t u : ℂ) (a b c d : Spinor) :
    antisym t u a b c d = direct t a b c d - direct u a b d c := by
  rw [antisym,relabel u a b d c,relabel t a b c d]
  ring

def crossed (a b c d : Four) :=
  ∑ j, sign j * ∑ i, sign i *
    trace (G c * (γ i * (G a * γ j * G d) * γ i) * (G b * γ j))

theorem trace_wrap_pair (A M B : SpinMatrix) :
    (∑ i, sign i * trace (A * (γ i * M * γ i) * B)) = trace (A * wrap M * B) := by
  simp only [wrap,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul]

theorem crossed_value (a b c d : Four) :
    crossed a b c d = -32 * g a b * g c d := by
  have he (j : Fin 4) : (∑ i, sign i * trace (G c * (γ i * (G a * γ j * G d) * γ i) *
      (G b * γ j))) = -2 * trace ((G c * G d) * (γ j * (G a * G b) * γ j)) := by
    rw [trace_wrap_pair,γ,wrap_three,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    simp only [mul_assoc]
  rw [crossed]
  simp only [he,mul_left_comm (sign _) (-2),← Finset.mul_sum]
  have hw (A M : SpinMatrix) : (∑ i, sign i * trace (A * (γ i * M * γ i))) =
      trace (A * wrap M) := by simpa using trace_wrap_pair A M 1
  rw [hw,wrap_two,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul,trace_two]
  ring


end
end FromAxioms.LeptonScattering
