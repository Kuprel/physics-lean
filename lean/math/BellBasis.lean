import math.WeylMatrices
import math.Measurement

/-!
# A complete maximally entangled basis at every positive dimension

Index the two copies by the cyclic group of order n. The first index
of a basis label shifts the input, the second supplies a character.
The conjugation convention makes the contraction exactly W/n.
-/
namespace Theory.Teleport
noncomputable section
open Matrix WeylMatrices Universal Composite Measurement
open scoped ComplexOrder

variable {n : ℕ} [NeZero n]

def amp (n : ℕ) : ℂ := ↑(Real.sqrt (n : ℝ)⁻¹)

theorem amp_sq (n : ℕ) : amp n * amp n = (n : ℂ)⁻¹ := by
  unfold amp
  rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simp

def bell (j : Index n) (x : Index n) := amp n * star (op j x.2 x.1)

private theorem entry (i j x y : Index n) :
    bell i x * star (bell j y) =
      (n : ℂ)⁻¹ * (op j y.2 y.1 * star (op i x.2 x.1)) := by
  have h : star (amp n) = amp n := Complex.conj_ofReal _
  rw [bell,bell,star_mul,star_star,h,← amp_sq]
  ring

theorem complete (n : ℕ) [NeZero n] :
    ∑ j : Index n, ketbra (bell j) (bell j) = 1 := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply,ketbra_apply,entry,← Finset.mul_sum,coefficients]
  by_cases h : a = c <;> by_cases k : b = d <;>
    simp [Matrix.one_apply,h,k,Ne.symm,eq_comm,inv_mul_cancel₀ nz]

theorem inner (j k : Index n) :
    star (bell j) ⬝ᵥ bell k = if j = k then 1 else 0 := by
  let V : Matrix (Index n) (Index n) ℂ := Matrix.of fun x i => bell i x
  have h : V * Vᴴ = 1 := by
    rw [← complete]
    ext x y
    simp only [V,Matrix.mul_apply,conjTranspose_apply,of_apply,Matrix.sum_apply,ketbra_apply]
  have hk := congrArg (fun A : Matrix (Index n) (Index n) ℂ => A j k) (mul_eq_one_comm.mp h)
  simpa [V,Matrix.mul_apply,Matrix.one_apply,dotProduct,conjTranspose_apply] using hk

/-- The Bell projectors form one projective measurement. -/
theorem projective (n : ℕ) [NeZero n] :
    Projective (fun j : Index n => ketbra (bell j) (bell j)) := by
  refine ⟨fun j => ketbra_conjTranspose _ _,fun j => ?_,fun i j hij => ?_,complete n⟩
  · rw [ketbra_mul_ketbra,inner,ite_eq_left rfl,one_smul]
  · rw [ketbra_mul_ketbra,inner,ite_eq_right hij,zero_smul]

/-- Both reduced operators are the maximally mixed state. -/
theorem marginals (j : Index n) :
    ptraceA (ketbra (bell j) (bell j)) = (n : ℂ)⁻¹ • (1 : Square n) ∧
    ptraceB (ketbra (bell j) (bell j)) = (n : ℂ)⁻¹ • (1 : Square n) := by
  constructor
  · ext a b
    rw [ptraceA_apply]
    simp only [ketbra_apply,entry,← Finset.mul_sum]
    change (n : ℂ)⁻¹ * (op j * (op j)ᴴ) b a = _
    rw [mul_eq_one_comm.mp (WeylMatrices.unitary j)]
    simp [Matrix.one_apply,eq_comm]
  · ext a b
    rw [ptraceB_apply]
    simp only [ketbra_apply,entry,← Finset.mul_sum]
    have e : ∑ i, op j i b * star (op j i a) = ((op j)ᴴ * op j) a b := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e,WeylMatrices.unitary]
    rfl

/-- Contraction of the sender's Bell bra with the shared Bell vector.
The result maps the input directly to the receiver's register. -/
def transfer (j : Index n) : Square n :=
  Matrix.of fun b a => ∑ k, star (bell j (a,k)) * bell 0 (k,b)

theorem contraction (j : Index n) : transfer j = (n : ℂ)⁻¹ • op j := by
  ext b a
  simp only [transfer,of_apply,mul_comm (star (bell j _)),entry,op_zero]
  simp [Matrix.one_apply,apply_ite]

end
end Theory.Teleport
