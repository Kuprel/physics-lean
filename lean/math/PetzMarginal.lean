import math.PetzChannel
import math.ConditionalInformation
import math.ScaledEntropy

/-!
# Relative entropy against the marginal reference

Use the unnormalized reference I ⊗ ρ_B. Its support always contains that
of the joint state, so the difference of relative entropies on discarding
the last register gives conditional mutual information without ∞ − ∞.
-/
namespace Theory.Petz
open Matrix QuantumChannels RelativeEntropy Composite Shannon
  StrongSubadditivity ConditionalInformation ScaledEntropy
open scoped ComplexOrder Kronecker
noncomputable section

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem projection_tensor {T : Matrix B B ℂ} (ht : T.PosSemidef) :
    projection ((1 : Matrix A A ℂ) ⊗ₖ T) = (1 : Matrix A A ℂ) ⊗ₖ projection T := by
  rw [projection,root,inverseRoot,one_tensor_cfc ht,one_tensor_cfc ht,
    ← mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem marginal_project {ρ : Matrix (A × B) (A × B) ℂ} (hp : ρ.PosSemidef) :
    ρ * projection ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) = ρ := by
  let τ := ptraceA ρ
  have ht : τ.PosSemidef := ptraceA_posSemidef hp
  let P := (1 : Matrix A A ℂ) ⊗ₖ projection τ
  have pp : P * P = P := by
    unfold P
    rw [← mul_kronecker_mul,Matrix.one_mul,projection_sq]
  have pa : Pᴴ = P := by
    unfold P
    rw [conjTranspose_kronecker,conjTranspose_one,projection_star]
  have ep : (ρ * P).trace = ρ.trace := by
    rw [show P = (1 : Matrix A A ℂ) ⊗ₖ projection τ from rfl,reduced_state,
      mul_projection ht,ptraceA_trace]
  have z : (ρ * ((1-P)ᴴ * (1-P))).trace.re = 0 := by
    rw [conjTranspose_sub,conjTranspose_one,pa,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub P,Matrix.mul_one,pp,sub_self,sub_zero,Matrix.mul_sub,Matrix.mul_one,
      trace_sub,ep,sub_self,Complex.zero_re]
  have e := congrArg conjTranspose (vanish_of_trace hp z)
  rw [conjTranspose_mul,hp.isHermitian.eq,conjTranspose_sub,conjTranspose_one,pa,
    conjTranspose_zero,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at e
  rw [projection_tensor ht]
  exact e.symm

theorem marginal_support {ρ : Matrix (A × B) (A × B) ℂ} (hp : ρ.PosSemidef) :
    Supported ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) := by
  let σ := (1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ
  have hq : σ.PosSemidef := PosSemidef.one.kronecker (ptraceA_posSemidef hp)
  rw [supported_iff_kernel hp hq]
  intro v hv
  have e : projection σ *ᵥ v = 0 := by
    rw [← inv_root,← inv_mul hq,← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_zero,mulVec_zero]
  have ep : ρ * projection σ = ρ := marginal_project hp
  calc
    _ = (ρ * projection σ) *ᵥ v := by rw [ep]
    _ = 0 := by rw [← mulVec_mulVec,e,mulVec_zero]

theorem marginal_entropy {ρ : Matrix (A × B) (A × B) ℂ} (hp : ρ.PosSemidef) :
    relativeEntropy ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) =
      ↑(vonNeumann 1 (ptraceA ρ) - vonNeumann 1 ρ) := by
  rw [of_support (marginal_support hp),Matrix.mul_sub,trace_sub,Complex.sub_re,
    one_tensor_cfc (ptraceA_posSemidef hp),reduced_state,EReal.coe_eq_coe_iff]
  unfold vonNeumann
  ring

theorem equality_iff_cmi {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hp : ρ.PosSemidef) :
    relativeEntropy (discardC ρ) ((1 : Matrix A A ℂ) ⊗ₖ ptraceB (ptraceA ρ)) =
      relativeEntropy ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) ↔
    conditionalMutualInformation 1 ρ = 0 := by
  have h : (discardC ρ).PosSemidef :=
    ptraceB_posSemidef (hp.submatrix (Equiv.prodAssoc A B C))
  rw [← discardC_commute,marginal_entropy h,marginal_entropy hp,EReal.coe_eq_coe_iff,
    conditionalMutualInformation,discardC_commute]
  constructor <;> intro he <;> linarith

end
end Theory.Petz
