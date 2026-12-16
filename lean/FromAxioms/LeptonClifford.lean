import FromAxioms.GordonCurrent

/-!
# Gamma traces and metric contractions for lepton scattering

All contractions use a time-positive orthonormal basis. G and g
are the Dirac matrices and scalar product of `GordonCurrent`.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

def unit (i : Fin 4) : Four := Pi.single i 1
def sign (i : Fin 4) : ℂ := if i = 0 then 1 else -1
def γ (i : Fin 4) := G (unit i)

theorem sym (a b : Four) : g a b = g b a := by
  simp only [g,QED.dot_expand]
  ring_nf

theorem metric (i j : Fin 4) :
    g (unit i) (unit j) = if i = j then sign i else 0 := by
  rw [g,unit,unit,QED.dot_single]
  fin_cases i <;> fin_cases j <;> simp [Forces.eta,Forces.sgn,sign]

theorem coord (i : Fin 4) (a : Four) : g (unit i) a = sign i * a i := by
  fin_cases i <;> simp [unit,g,QED.dot_expand,sign]

theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by unfold sign; split <;> simp

theorem contracted (a b : Four) :
    ∑ i, sign i * g (unit i) a * g (unit i) b = g a b := by
  simp only [coord,← mul_assoc,sign_sq,one_mul]
  simp [Fin.sum_univ_four,g,QED.dot_expand,sign]
  ring

theorem resolve (a : Four) :
    ∑ i, (sign i * g (unit i) a) • γ i = G a := by
  simp only [coord,← mul_assoc,sign_sq,one_mul]
  simp only [γ,G,unit,QED.slash_single]
  unfold slash
  simp only [Finset.smul_sum,QED.real_smul_matrix,smul_smul,mul_comm (-I)]

def wrap (M : SpinMatrix) : SpinMatrix := ∑ i, sign i • (γ i * M * γ i)

theorem wrap_id : wrap 1 = (4:ℂ) • (1:SpinMatrix) := by
  simp only [wrap,mul_one,γ,square,metric,if_true,smul_smul,sign_sq,one_smul]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

theorem wrap_cons (p : Four) (M : SpinMatrix) :
    wrap (G p * M) = (2:ℂ) • (M * G p) - G p * wrap M := by
  have he (i : Fin 4) : sign i • (γ i * (G p * M) * γ i) =
      (2:ℂ) • (M * ((sign i * g (unit i) p) • γ i)) -
        G p * (sign i • (γ i * M * γ i)) := by
    rw [← mul_assoc (γ i) (G p),γ,FormFactor.shift,sub_mul,sub_mul,
      Matrix.smul_mul,one_mul,Matrix.smul_mul,smul_sub,Matrix.mul_smul,Matrix.mul_smul,
      smul_smul,smul_smul]
    simp only [mul_assoc]
    module
  simp only [wrap,he,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.mul_sum,resolve]


theorem wrap_one (p : Four) : wrap (G p) = (-2:ℂ) • G p := by
  have h := wrap_cons p 1
  simp only [one_mul,mul_one,wrap_id,Matrix.mul_smul] at h
  rw [h]
  module

theorem wrap_two (p k : Four) :
    wrap (G p * G k) = (4*g p k) • (1 : SpinMatrix) := by
  rw [wrap_cons,wrap_one,Matrix.mul_smul,FormFactor.shift p k]
  module

theorem wrap_three (a b c : Four) :
    wrap (G a * G b * G c) = (-2:ℂ) • (G c * G b * G a) := by
  rw [mul_assoc,wrap_cons,wrap_two,Matrix.mul_smul,mul_one,FormFactor.shift b c,sub_mul,
    Matrix.smul_mul,one_mul]
  module


end
end FromAxioms.LeptonScattering
