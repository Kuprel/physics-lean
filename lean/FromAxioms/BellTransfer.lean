import FromAxioms.Composite
import FromAxioms.Universal

/-!
# Teleporting a qubit with a Bell measurement

Contract the input and the shared Bell pair with a Bell bra on the sender's
two registers. The induced maps on the receiver are computed before any
correction. All matrix identities also hold on off-diagonal input operators.
-/
namespace FromAxioms.BellTransfer
open Matrix Universal
noncomputable section
abbrev Bit := Fin 2
abbrev Mat := Matrix Bit Bit ℂ

def pauli (j : Fin 4) : Mat :=
  ![!![1,0;0,1], !![1,0;0,-1], !![0,1;1,0], !![0,1;-1,0]] j

def amp : ℂ := (Real.sqrt (1/2) : ℂ)
theorem amp_sq : amp * amp = 1/2 := by
  unfold amp
  rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def bell (j : Fin 4) (x : Bit × Bit) := amp * pauli j x.2 x.1

theorem basis : ∑ j, ketbra (bell j) (bell j) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hc : (starRingEnd ℂ) amp = amp := Complex.conj_ofReal _
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.sum_apply,Fin.sum_univ_succ,ketbra_apply,bell,star_mul,
      hc,pauli,one_apply,amp_sq]

theorem unit (j : Fin 4) : (pauli j)ᴴ * pauli j = 1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,one_apply]

/-- The source shares bell 0 and measures in the full bell basis. -/
def transfer (j : Fin 4) : Mat :=
  of fun b a => ∑ k : Bit, star (bell j (a,k)) * bell 0 (k,b)

theorem contraction (j : Fin 4) : transfer j = (1/2 : ℂ) • pauli j := by
  ext a b
  have hc : (starRingEnd ℂ) amp = amp := Complex.conj_ofReal _
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [transfer,Fin.sum_univ_two,bell,star_mul,hc,pauli,amp_sq]

def output (j : Fin 4) (ρ : Mat) := transfer j * ρ * (transfer j)ᴴ

theorem branch (j : Fin 4) (ρ : Mat) :
    output j ρ = (1/4 : ℂ) • (pauli j * ρ * (pauli j)ᴴ) := by
  rw [output,contraction,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  norm_num

theorem teleport (ρ : Mat) (h : ρ.trace = 1) :
    (∀ j, (output j ρ).trace = 1/4) ∧
    ∑ j, output j ρ = (1/2 : ℂ) • (1 : Mat) ∧
    ∀ j, (pauli j)ᴴ * ((4 : ℂ) • output j ρ) * pauli j = ρ := by
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · rw [branch,trace_smul,trace_mul_cycle,unit,Matrix.one_mul,h,smul_eq_mul,mul_one]
  · have eq : ρ 0 0 + ρ 1 1 = 1 := by simpa [trace,Fin.sum_univ_two] using h
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.sum_apply,Fin.sum_univ_succ,branch,pauli,Matrix.mul_apply,one_apply] <;>
      linear_combination (norm := ring) (1/2 : ℂ) * eq
  · rw [branch,smul_smul,show (4:ℂ)*(1/4) = 1 by norm_num,one_smul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc, unit,Matrix.one_mul,
      Matrix.mul_assoc,unit,Matrix.mul_one]

end
end FromAxioms.BellTransfer
