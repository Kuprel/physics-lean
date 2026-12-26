import math.HolographicEntropy

/-!
# One reference test for exact reconstruction

The maximally entangled input tests every matrix unit simultaneously.
The single entropy equality on the maximally mixed state detects
correctability, including coherence with arbitrary references.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Composite ComplementRecovery Universal Shannon Entanglement
  ConditionalInformation QuantumIsolation TraceDistance Real
open scoped ComplexOrder Kronecker

variable (K : Type*) [Fintype K] [DecidableEq K]

def flat : Matrix K K ℂ := diagonal fun _ => (Fintype.card K : ℂ)⁻¹

def amp := (↑(Real.sqrt (Fintype.card K : ℝ)⁻¹) : ℂ)

omit [DecidableEq K] in
theorem amp_sq : amp K * star (amp K) = (Fintype.card K : ℂ)⁻¹ := by
  rw [amp,Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

def pair (x : K × K) : ℂ := if x.2 = x.1 then amp K else 0

theorem flat_pos : (flat K).PosSemidef :=
  PosSemidef.diagonal fun _ => by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨by simp [show (0:ℝ) ≤ (Fintype.card K : ℝ)⁻¹ by positivity],rfl⟩

theorem unit_pair (i j : K) :
    ketbra (column (pair K) i) (column (pair K) j) =
    (Fintype.card K : ℂ)⁻¹ • (single i j 1 : Matrix K K ℂ) := by
  ext a b
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [ketbra_apply,column,pair,hi,hj]
  exact amp_sq K

theorem pair_left : ptraceB (ketbra (pair K) (pair K)) = flat K := by
  have h : ptraceB (ketbra (pair K) (pair K)) =
      ∑ r, ketbra (column (pair K) r) (column (pair K) r) := by
    ext i j
    rw [ptraceB_apply,Matrix.sum_apply]
    rfl
  simp_rw [h,unit_pair]
  rw [← Finset.smul_sum,sum_single_one]
  ext i j
  simp [flat,diagonal_apply,Matrix.one_apply]

theorem pair_right : ptraceA (ketbra (pair K) (pair K)) = flat K := by
  rw [← pair_left]
  ext i j
  rw [ptraceA_apply,ptraceB_apply]
  simp [ketbra_apply,pair,eq_comm]

variable [Nonempty K]

theorem flat_trace : (flat K).trace = 1 := by
  simp [flat,trace_diagonal,Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

theorem pair_norm : star (pair K) ⬝ᵥ pair K = 1 := by
  rw [← ketbra_trace,← ptraceB_trace,pair_left,flat_trace]

theorem flat_entropy : vonNeumann 1 (flat K) = log (Fintype.card K) := by
  have h := (vonNeumann_eq_diag_iff 1 one_pos (flat_pos K)).mpr (by simp [flat])
  rw [h]
  simpa [flat,← Complex.ofReal_natCast,← Complex.ofReal_inv] using
    uniform_entropy 1 (Fintype.card_pos (α := K))

variable {K} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {V : Matrix (A × B) K ℂ}

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem one_test {τ : Matrix A A ℂ} :
    joint V (pair K) = flat K ⊗ₖ τ ↔ Private V τ := by
  constructor
  · intro h
    apply private_iff.mpr
    intro a b
    ext j i
    have e := congrArg (fun M => M (i,a) (j,b)) h
    change joint V (pair K) (i,a) (j,b) = _ at e
    rw [joint_entry,unit_pair,lost_entry,Matrix.mul_smul,trace_smul,trace_mul_single,
      MulOpposite.op_one,one_smul,kronecker_apply,flat,diagonal_apply] at e
    have hc : (Fintype.card K : ℂ)⁻¹ ≠ 0 := by positivity
    apply mul_left_cancel₀ hc
    rw [← smul_eq_mul,e,Matrix.smul_apply,Matrix.one_apply]
    simp [eq_comm,mul_ite,ite_mul]
  intro h
  rw [joint_product h,pair_right]

theorem reference_criterion (hv : Vᴴ * V = 1) :
    Recovers V ↔ defect V (flat K) = 0 := by
  constructor
  · intro h
    exact sub_eq_zero.mpr (entropy hv h (flat_pos K) (flat_trace K)).symm
  intro h
  rw [← pair_left K,defect_eq hv,mutualInformation,sub_eq_zero,eq_comm] at h
  have tr : (joint V (pair K)).trace = 1 := by
    rw [← ptraceB_trace,joint_reference hv,pair_right,flat_trace]
  have hj := (vonNeumann_subadd_eq_iff _ one_pos (joint_pos V (pair K)) tr).mp h
  rw [joint_reference hv,pair_right] at hj
  exact (recovery hv).mpr ⟨_,one_test.mp hj⟩

/-- A single scalar equality implies reconstruction of *all* logical
operators and fixes the entropy formula for every input state. -/
theorem reconstruction_iff (hv : Vᴴ * V = 1) :
    Reconstructs V ↔ vonNeumann 1 (kept V (flat K)) =
      log (Fintype.card K) + vonNeumann 1 (lost V (flat K)) := by
  rw [← criterion hv,reference_criterion hv,defect,flat_entropy,sub_eq_zero,eq_comm]

theorem all_states (hv : Vᴴ * V = 1) (h : Reconstructs V) {ρ : Matrix K K ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    lost V ρ = lost V (flat K) ∧
    vonNeumann 1 (kept V ρ) = vonNeumann 1 ρ + vonNeumann 1 (lost V (flat K)) := by
  obtain ⟨τ,hτ⟩ := (wedge hv).mp h
  have e : lost V ρ = lost V (flat K) := by rw [hτ ρ,hτ (flat K),ht,flat_trace]
  exact ⟨e,by rw [entropy hv ((criterion hv).mpr h) hp ht,e]⟩

end
end Theory.HolographicCode
