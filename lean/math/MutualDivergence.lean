import math.PetzMarginal

/-!
# Mutual information as a relative entropy, including kernels

The logarithm of a tensor product splits on the joint support. At a
zero eigenvalue the unweighted logarithm identity would fail. Keep the
support projections until they act on the joint density matrix.
-/
namespace Theory.MutualDivergence
noncomputable section
open Matrix Petz RelativeEntropy ConditionalInformation Shannon Composite
  PureSpectral StrongSubadditivity Real
open scoped ComplexOrder Kronecker

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {X : Matrix A A ℂ} {Y : Matrix B B ℂ} {ρ : Matrix (A × B) (A × B) ℂ}

private def mass (x : ℝ) := √x * (√x)⁻¹

private theorem weight (T : Matrix A A ℂ) : cfc mass T = projection T := by
  rw [projection,root,inverseRoot,← cfc_mul _ _ _
    ((Matrix.finite_real_spectrum (A := T)).continuousOn _)
    ((Matrix.finite_real_spectrum (A := T)).continuousOn _)]
  rfl

private theorem split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (x*y) = log x * mass y + mass x * log y := by
  rcases hx.eq_or_lt with e|h
  · simp [← e,mass]
  rcases hy.eq_or_lt with e|k
  · simp [← e,mass]
  simp [mass,log_mul h.ne' k.ne',(sqrt_pos_of_pos h).ne',(sqrt_pos_of_pos k).ne']

theorem product_log (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    cfc log (X ⊗ₖ Y) = cfc log X ⊗ₖ projection Y + projection X ⊗ₖ cfc log Y := by
  let p := hx.isHermitian.eigenvalues
  let q := hy.isHermitian.eigenvalues
  let U : Matrix A A ℂ := hx.isHermitian.eigenvectorUnitary
  let V : Matrix B B ℂ := hy.isHermitian.eigenvectorUnitary
  let W := U ⊗ₖ V
  have u : U * Uᴴ = 1 := Unitary.coe_mul_star_self hx.isHermitian.eigenvectorUnitary
  have u' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hx.isHermitian.eigenvectorUnitary
  have v : V * Vᴴ = 1 := Unitary.coe_mul_star_self hy.isHermitian.eigenvectorUnitary
  have v' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hy.isHermitian.eigenvectorUnitary
  have w : W * Wᴴ = 1 := by
    rw [show W = U ⊗ₖ V from rfl,conjTranspose_kronecker,← mul_kronecker_mul,u,v,one_kronecker_one]
  have w' : Wᴴ * W = 1 := by
    rw [show W = U ⊗ₖ V from rfl,conjTranspose_kronecker,← mul_kronecker_mul,u',v',one_kronecker_one]
  have ex : X = U * diagR p * Uᴴ := hx.isHermitian.spectral_theorem
  have ey : Y = V * diagR q * Vᴴ := hy.isHermitian.spectral_theorem
  have lift (s : A → ℝ) (t : B → ℝ) :
      W * diagR (fun i => s i.1 * t i.2) * Wᴴ =
      (U * diagR s * Uᴴ) ⊗ₖ (V * diagR t * Vᴴ) := by
    rw [mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,diagR,diagR,diagR,
      diagonal_kronecker_diagonal]
    simp only [Complex.ofReal_mul,W]
  have e : X ⊗ₖ Y = W * diagR (fun i => p i.1 * q i.2) * Wᴴ := by rw [lift,← ex,← ey]
  have d : diagR (log ∘ (fun i : A × B => p i.1 * q i.2)) =
      diagR (fun i => log (p i.1) * mass (q i.2)) +
      diagR (fun i => mass (p i.1) * log (q i.2)) := by
    rw [diagR,diagR,diagR,diagonal_add]
    congr 1
    funext i
    rw [Function.comp_apply,← Complex.ofReal_add,split (hx.eigenvalues_nonneg _) (hy.eigenvalues_nonneg _)]
  rw [of_spectrum (hx.kronecker hy).isHermitian w w' e,d,Matrix.mul_add,Matrix.add_mul,
    ← weight,← weight,of_spectrum hx.isHermitian u u' ex,of_spectrum hy.isHermitian v v' ey,
    of_spectrum hx.isHermitian u u' ex,of_spectrum hy.isHermitian v v' ey]
  exact congrArg₂ (· + ·) (lift (log ∘ p) (mass ∘ q)) (lift (mass ∘ p) (log ∘ q))

theorem left_project (hp : ρ.PosSemidef) :
    ρ * (projection (ptraceB ρ) ⊗ₖ (1 : Matrix B B ℂ)) = ρ := by
  let P := projection (ptraceB ρ) ⊗ₖ (1 : Matrix B B ℂ)
  have pp : P * P = P := by
    unfold P
    rw [← mul_kronecker_mul,Matrix.one_mul,projection_sq]
  have pa : Pᴴ = P := by
    unfold P
    rw [conjTranspose_kronecker,conjTranspose_one,projection_star]
  have ep : (ρ * P).trace = ρ.trace := by
    unfold P
    rw [reduced_state_alice,mul_projection (ptraceB_posSemidef hp),ptraceB_trace]
  have z : (ρ * ((1-P)ᴴ * (1-P))).trace.re = 0 := by
    rw [conjTranspose_sub,conjTranspose_one,pa,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub P,Matrix.mul_one,pp,sub_self,sub_zero,Matrix.mul_sub,Matrix.mul_one,
      trace_sub,ep,sub_self,Complex.zero_re]
  have e := congrArg conjTranspose (vanish_of_trace hp z)
  rw [conjTranspose_mul,hp.isHermitian.eq,conjTranspose_sub,conjTranspose_one,pa,
    conjTranspose_zero,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at e
  exact e.symm

theorem right_project (hp : ρ.PosSemidef) :
    ρ * ((1 : Matrix A A ℂ) ⊗ₖ projection (ptraceA ρ)) = ρ := by
  simpa only [projection_tensor (ptraceA_posSemidef hp)] using marginal_project hp

/-- A smaller support projection is absorbed by a larger one. -/
private theorem nested (hp : X.PosSemidef) {T : Matrix A A ℂ} (ht : T.PosSemidef)
    (hs : Supported X T) : projection X * projection T = projection X := by
  rw [← inv_root X,Matrix.mul_assoc,support_root hp ht hs]

private theorem left_of_support (hp : ρ.PosSemidef) (hx : X.PosSemidef)
    (hs : Supported (ptraceB ρ) X) :
    ρ * (projection X ⊗ₖ (1 : Matrix B B ℂ)) = ρ := by
  have h := congrArg (· * (projection X ⊗ₖ (1 : Matrix B B ℂ))) (left_project hp)
  rw [Matrix.mul_assoc,← mul_kronecker_mul,nested (ptraceB_posSemidef hp) hx hs,
    Matrix.one_mul,left_project hp] at h
  exact h.symm

private theorem right_of_support (hp : ρ.PosSemidef) (hy : Y.PosSemidef)
    (hs : Supported (ptraceA ρ) Y) :
    ρ * ((1 : Matrix A A ℂ) ⊗ₖ projection Y) = ρ := by
  have h := congrArg (· * ((1 : Matrix A A ℂ) ⊗ₖ projection Y)) (right_project hp)
  rw [Matrix.mul_assoc,← mul_kronecker_mul,nested (ptraceA_posSemidef hp) hy hs,
    Matrix.one_mul,right_project hp] at h
  exact h.symm

/-- Support can be tested separately on the two subsystems, even when
the reference factors are singular. -/
theorem product_support_iff (hp : ρ.PosSemidef) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    Supported ρ (X ⊗ₖ Y) ↔ Supported (ptraceB ρ) X ∧ Supported (ptraceA ρ) Y := by
  constructor
  · intro h
    constructor
    · intro E he heq
      have zero : (X * E).trace = 0 :=
        Complex.ext heq (Capacity.trace_mul_posSemidef_nonneg _ _ hx he).2
      rw [← reduced_state_alice]
      apply h _ (he.kronecker PosSemidef.one)
      rw [← mul_kronecker_mul,trace_kronecker,zero,zero_mul,Complex.zero_re]
    intro E he heq
    have zero : (Y * E).trace = 0 :=
      Complex.ext heq (Capacity.trace_mul_posSemidef_nonneg _ _ hy he).2
    rw [← reduced_state]
    apply h _ (PosSemidef.one.kronecker he)
    rw [← mul_kronecker_mul,trace_kronecker,zero,mul_zero,Complex.zero_re]
  rintro ⟨hs,ht⟩
  rw [supported_iff_kernel hp (hx.kronecker hy)]
  intro v hv
  have e : (projection X ⊗ₖ projection Y) *ᵥ v = 0 := by
    rw [← inv_root,← inv_root,← inv_mul hx,← inv_mul hy,mul_kronecker_mul,
      mul_kronecker_mul,← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_zero,mulVec_zero]
  have j : ρ * (projection X ⊗ₖ projection Y) = ρ := by
    simpa only [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using
      (congrArg (· * ((1 : Matrix A A ℂ) ⊗ₖ projection Y)) (left_of_support hp hx hs)).trans
        (right_of_support hp hy ht)
  calc
    _ = (ρ * (projection X ⊗ₖ projection Y)) *ᵥ v := by rw [j]
    _ = 0 := by rw [← mulVec_mulVec,e,mulVec_zero]

theorem product_support (hp : ρ.PosSemidef) : Supported ρ (ptraceB ρ ⊗ₖ ptraceA ρ) :=
  (product_support_iff hp (ptraceB_posSemidef hp) (ptraceA_posSemidef hp)).mpr
    ⟨fun _ _ h => h,fun _ _ h => h⟩

/-- Relative entropy to an arbitrary product equals the mutual information
plus the two marginal divergences. All three matrices may have kernels.
If either marginal support fails, both sides are infinite. -/
theorem product_chain (hp : ρ.PosSemidef) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    relativeEntropy ρ (X ⊗ₖ Y) = ↑(mutualInformation 1 ρ) +
      (relativeEntropy (ptraceB ρ) X + relativeEntropy (ptraceA ρ) Y) := by
  have crit := product_support_iff hp hx hy
  by_cases hs : Supported (ptraceB ρ) X
  · by_cases ht : Supported (ptraceA ρ) Y
    · have a (T : Matrix A A ℂ) :
          ρ * (T ⊗ₖ projection Y) = ρ * (T ⊗ₖ (1 : Matrix B B ℂ)) := by
        simpa only [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using
          congrArg (· * (T ⊗ₖ (1 : Matrix B B ℂ))) (right_of_support hp hy ht)
      have b (T : Matrix B B ℂ) :
          ρ * (projection X ⊗ₖ T) = ρ * ((1 : Matrix A A ℂ) ⊗ₖ T) := by
        simpa only [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using
          congrArg (· * ((1 : Matrix A A ℂ) ⊗ₖ T)) (left_of_support hp hx hs)
      rw [of_support (crit.mpr ⟨hs,ht⟩),of_support hs,of_support ht,product_log hx hy,
        Matrix.mul_sub,Matrix.mul_add,a,b,trace_sub,trace_add,reduced_state_alice,reduced_state,
        Complex.sub_re,Complex.add_re,← EReal.coe_add,← EReal.coe_add,EReal.coe_eq_coe_iff]
      simp only [mutualInformation,vonNeumann,Matrix.mul_sub,trace_sub,Complex.sub_re]
      ring
    rw [top_iff.mpr (fun h => ht (crit.mp h).2),of_support hs,top_iff.mpr ht,
      EReal.coe_add_top,EReal.coe_add_top]
  rw [top_iff.mpr (fun h => hs (crit.mp h).1),top_iff.mpr hs]
  by_cases ht : Supported (ptraceA ρ) Y
  · rw [of_support ht,EReal.top_add_coe,EReal.coe_add_top]
  rw [top_iff.mpr ht,EReal.top_add_top,EReal.coe_add_top]

theorem identity (hp : ρ.PosSemidef) :
    relativeEntropy ρ (ptraceB ρ ⊗ₖ ptraceA ρ) = ↑(mutualInformation 1 ρ) := by
  rw [product_chain hp (ptraceB_posSemidef hp) (ptraceA_posSemidef hp),
    RelativeEntropy.self, RelativeEntropy.self,add_zero,add_zero]

end
end Theory.MutualDivergence
