import FromAxioms.LeptonClifford

/-!
# The spin-summed current tensor from Dirac traces

Use the standard completeness numerators G(p) ± m of the massive
particle and antiparticle. The minus sign of an exchanged pair of
identical external electrons is handled separately.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

theorem trace_two (p k : Four) : trace (G p * G k) = 4*g p k := by
  have h := congrArg trace (clifford p k)
  rw [trace_add,trace_mul_comm (G k),trace_smul,smul_eq_mul,trace_one,Fintype.card_fin] at h
  linear_combination h / 2

theorem trace_wrap (M : SpinMatrix) : trace (wrap M) = 4 * trace M := by
  have he (i : Fin 4) : trace (sign i • (γ i * M * γ i)) = trace M := by
    rw [trace_smul,trace_mul_cycle,γ,square,metric,if_pos rfl,Matrix.smul_mul,
      one_mul,trace_smul,smul_smul,sign_sq,one_smul]
  rw [wrap,trace_sum]
  simp [he]

theorem trace_three (a b c : Four) : trace (G a * G b * G c) = 0 := by
  have he (x y z : Four) := trace_wrap (G x * G y * G z)
  simp only [wrap_three,trace_smul,smul_eq_mul] at he
  linear_combination -(he a b c)/3 + (he c b a)/6

theorem trace_four (a b c d : Four) :
    trace (G a * G b * G c * G d) =
      4 * (g a b*g c d - g a c*g b d + g a d*g b c) := by
  have h₁ := congrArg (fun M => trace (M * G c * G d)) (clifford a b)
  have h₂ := congrArg (fun M => trace (G b * M * G d)) (clifford a c)
  have h₃ := congrArg (fun M => trace (G b * G c * M)) (clifford a d)
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_smul,trace_add,smul_eq_mul,← mul_assoc,trace_two] at h₁ h₂ h₃
  rw [trace_mul_cycle _ (G d) (G a),← mul_assoc] at h₃
  linear_combination (h₁ - h₂ + h₃) / 2

def leg (p : Four) (m : ℂ) := G p + m • (1:SpinMatrix)
def tensor (a b : Four) (m : ℂ) (i j : Fin 4) :=
  trace (leg a m * γ i * leg b (-m) * γ j)
def bilinear (a b : Four) (m : ℂ) (x y : Four) :=
  g x a * g y b + g x b * g y a - (g a b + m^2)*g x y

theorem tensor_value (a b : Four) (m : ℂ) (i j : Fin 4) :
    tensor a b m i j = 4 * bilinear a b m (unit i) (unit j) := by
  simp only [tensor,γ,leg,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_smul,trace_add,smul_eq_mul,trace_four,trace_three,trace_two,bilinear,
    sym a (unit i),sym a (unit j),sym b (unit j)]
  ring


end
end FromAxioms.LeptonScattering
