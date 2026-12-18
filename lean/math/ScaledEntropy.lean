import math.PureSpectral

/-!
# A scaled reference for conditional entropy

The logarithm at a zero eigenvalue is used only after multiplication by
the corresponding zero weight. Extended relative entropy handles a support
failure separately.
-/
namespace Theory.ScaledEntropy
open Matrix PureSpectral StrongSubadditivity Shannon RelativeEntropy Composite Real
open scoped Kronecker ComplexOrder
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem one_tensor_cfc {T : Matrix B B ℂ} (hT : T.PosSemidef) (f : ℝ → ℝ) :
    cfc f ((1 : Matrix A A ℂ) ⊗ₖ T) = (1 : Matrix A A ℂ) ⊗ₖ cfc f T := by
  let p := hT.isHermitian.eigenvalues
  let U : Matrix B B ℂ := hT.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hT.isHermitian.eigenvectorUnitary
  have hv : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.isHermitian.eigenvectorUnitary
  have e : T = U * diagR p * Uᴴ := hT.isHermitian.spectral_theorem
  let V := (1 : Matrix A A ℂ) ⊗ₖ U
  have vv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu,
      Matrix.one_mul,one_kronecker_one]
  have ww : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hv,
      Matrix.one_mul,one_kronecker_one]
  have lift (g : B → ℝ) :
      V * diagR (fun j => g j.2) * Vᴴ = (1 : Matrix A A ℂ) ⊗ₖ (U * diagR g * Uᴴ) := by
    have d : diagR (fun j : A × B => g j.2) = (1 : Matrix A A ℂ) ⊗ₖ diagR g := by
      rw [← Matrix.diagonal_one,diagR,diagR,diagonal_kronecker_diagonal]
      simp only [one_mul]
    unfold V
    rw [d,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have diag : (1 : Matrix A A ℂ) ⊗ₖ T = V * diagR (fun j => p j.2) * Vᴴ := by rw [lift,e]
  rw [of_spectrum (PosSemidef.one.kronecker hT).isHermitian vv ww diag,
    of_spectrum hT.isHermitian hu hv e]
  exact lift (f ∘ p)

omit [Fintype B] in
theorem scale_diag (c : ℝ) (p : B → ℝ) :
    c • diagR p = diagR (fun i => c * p i) := by
  rw [diagR,diagR,← diagonal_smul]
  congr 1
  funext i
  simp [Complex.real_smul]

theorem weight_one {T : Matrix B B ℂ} (hT : T.PosSemidef) (ht : T.trace = 1) :
    ∑ i, hT.isHermitian.eigenvalues i = 1 := by
  rw [hT.isHermitian.trace_eq_sum_eigenvalues] at ht
  simpa [Complex.re_sum] using congrArg Complex.re ht

theorem log_scale {T : Matrix B B ℂ} (hT : T.PosSemidef) (ht : T.trace = 1)
    {c : ℝ} (hc : 0 < c) :
    (T * cfc log (c • T)).trace.re = log c - vonNeumann 1 T := by
  let p := hT.isHermitian.eigenvalues
  let U : Matrix B B ℂ := hT.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hT.isHermitian.eigenvectorUnitary
  have hv : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.isHermitian.eigenvectorUnitary
  have e : T = U * diagR p * Uᴴ := hT.isHermitian.spectral_theorem
  have ec : c • T = U * diagR (fun i => c * p i) * Uᴴ := by
    rw [← scale_diag,Matrix.mul_smul,Matrix.smul_mul,← e]
  rw [of_spectrum (hT.smul hc.le).isHermitian hu hv ec,vonNeumann,
    of_spectrum hT.isHermitian hu hv e,e,diag_trace U hv,diag_trace U hv,neg_one_mul,sub_neg_eq_add]
  have a (i) : p i * log (c * p i) = p i * log c + p i * log (p i) := by
    by_cases q : p i = 0
    · simp [q]
    rw [log_mul hc.ne' q,mul_add]
  simp only [Function.comp_apply,a,Finset.sum_add_distrib,← Finset.sum_mul,
    show ∑ i, p i = 1 from weight_one hT ht,one_mul]

theorem conditional_lower {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) {c : ℝ} (hc : 0 < c) :
    ↑(vonNeumann 1 (ptraceA ρ) - vonNeumann 1 ρ - log c) ≤
      relativeEntropy ρ ((1 : Matrix A A ℂ) ⊗ₖ (c • ptraceA ρ)) := by
  by_cases hs : Supported ρ ((1 : Matrix A A ℂ) ⊗ₖ (c • ptraceA ρ))
  · have hb := ptraceA_posSemidef hρ
    rw [of_support hs,EReal.coe_le_coe_iff,mul_sub,trace_sub,Complex.sub_re,
      one_tensor_cfc (hb.smul hc.le),reduced_state,log_scale hb (by rwa [ptraceA_trace]) hc]
    unfold vonNeumann
    linarith
  · rw [top_iff.mpr hs]
    exact le_top

/-- A trace-one operator proportional to a projection has entropy minus
the logarithm of its common positive eigenvalue. -/
theorem flat {T : Matrix B B ℂ} (hT : T.PosSemidef) (ht : T.trace = 1)
    {c : ℝ} (he : T * T = c • T) : vonNeumann 1 T = -log c := by
  let p := hT.isHermitian.eigenvalues
  let U : Matrix B B ℂ := hT.isHermitian.eigenvectorUnitary
  have hv : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.isHermitian.eigenvectorUnitary
  have e : T = U * diagR p * Uᴴ := hT.isHermitian.spectral_theorem
  have d : diagR p * diagR p = c • diagR p := by
    have q := congrArg (fun M => Uᴴ * M * U) he
    rw [e] at q
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,
      hv,Matrix.one_mul,Matrix.mul_one] at q
    exact q
  have eq (i) : p i * log (p i) = p i * log c := by
    have q := congrArg (fun M => M i i) d
    rw [scale_diag,diagR,diagR,diagonal_mul_diagonal,diagonal_apply_eq,diagonal_apply_eq,
      ← Complex.ofReal_mul,Complex.ofReal_inj] at q
    by_cases z : p i = 0
    · rw [z,zero_mul,zero_mul]
    · rw [mul_right_cancel₀ z q]
  rw [vonNeumann_eq_shannon 1 hT,shannon]
  change -1 * (∑ i, p i * log (p i)) = _
  simp_rw [eq]
  rw [← Finset.sum_mul,show ∑ i, p i = 1 from weight_one hT ht,one_mul,neg_one_mul]

end
end Theory.ScaledEntropy
