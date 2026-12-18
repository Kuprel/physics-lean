import math.HolographicCode
import math.QuantumIsolation

/-!
# Entropy of a reconstructing boundary region

Purify the logical state with a reference. The defect in the boundary
entropy formula equals the mutual information between the reference
and the erased part. Exact recovery kills this term. The remaining
offset is the entropy of one fixed state, independent of the logical
input. No particular encoding circuit or number of edge modes is used.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Composite ComplementRecovery Universal Shannon Entanglement
  ConditionalInformation QuantumIsolation TraceDistance
open scoped ComplexOrder Kronecker

variable {K A B R : Type*} [Fintype K] [Fintype A] [Fintype B] [Fintype R]
  {V : Matrix (A × B) K ℂ} {ρ : Matrix K K ℂ}

def column (ψ : K × R → ℂ) (r : R) (k : K) := ψ (k,r)

def wave (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) (x : (R × A) × B) :=
  (V *ᵥ column ψ x.1.1) (x.1.2,x.2)

def joint (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) :=
  ptraceB (ketbra (wave V ψ) (wave V ψ))

omit [Fintype R] [Fintype A] in
theorem joint_entry (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) (r s : R) (a b : A) :
    joint V ψ (r,a) (s,b) = lost V (ketbra (column ψ r) (column ψ s)) a b := by
  rw [lost,ketbra,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  rfl

omit [Fintype A] in
theorem traced (V : Matrix A K ℂ) (ψ : K × R → ℂ) :
    ∑ r, ketbra (V *ᵥ column ψ r) (V *ᵥ column ψ r) =
      V * ptraceB (ketbra ψ ψ) * Vᴴ := by
  have h : ptraceB (ketbra ψ ψ) = ∑ r, ketbra (column ψ r) (column ψ r) := by
    ext i j
    rw [ptraceB_apply,Matrix.sum_apply]
    rfl
  rw [h,Matrix.mul_sum,Matrix.sum_mul]
  simp only [ketbra,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

omit [Fintype A] in
theorem joint_lost (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) :
    ptraceA (joint V ψ) = lost V (ptraceB (ketbra ψ ψ)) := by
  ext a b
  rw [ptraceA_apply,lost,← traced,ptraceB_apply]
  simp only [Matrix.sum_apply,joint,ptraceB_apply]
  exact Finset.sum_comm

omit [Fintype B] in
theorem wave_kept (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) :
    ptraceA (ketbra (wave V ψ) (wave V ψ)) = kept V (ptraceB (ketbra ψ ψ)) := by
  ext b c
  rw [ptraceA_apply,kept,← traced,ptraceA_apply,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  exact Finset.sum_comm

variable [DecidableEq K]

omit [Fintype R] in
theorem joint_reference (hv : Vᴴ * V = 1) (ψ : K × R → ℂ) :
    ptraceB (joint V ψ) = ptraceA (ketbra ψ ψ) := by
  ext r s
  rw [ptraceB_apply,ptraceA_apply]
  simp_rw [joint_entry]
  exact lost_trace hv (ketbra (column ψ r) (column ψ s))

omit [Fintype R] [Fintype A] [DecidableEq K] in
theorem joint_product {τ : Matrix A A ℂ} (h : Private V τ) (ψ : K × R → ℂ) :
    joint V ψ = ptraceA (ketbra ψ ψ) ⊗ₖ τ := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [joint_entry,h _,Matrix.smul_apply,smul_eq_mul,kronecker_apply]
  rfl

variable [DecidableEq A] [DecidableEq B] [DecidableEq R]

def defect (V : Matrix (A × B) K ℂ) (ρ : Matrix K K ℂ) :=
  vonNeumann 1 ρ + vonNeumann 1 (lost V ρ) - vonNeumann 1 (kept V ρ)

theorem defect_eq (hv : Vᴴ * V = 1) (ψ : K × R → ℂ) :
    defect V (ptraceB (ketbra ψ ψ)) = mutualInformation 1 (joint V ψ) := by
  rw [defect,mutualInformation,joint_reference hv,joint_lost,
    pure_reduced_entropy,← wave_kept V ψ,← pure_reduced_entropy 1 (wave V ψ)]
  rfl

omit [DecidableEq R] in
theorem defect_nonneg (hv : Vᴴ * V = 1) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    0 ≤ defect V ρ := by
  obtain ⟨ψ,_,rfl⟩ := purification hp ht
  rw [defect_eq hv]
  exact mutual_nonneg 1 one_pos (ptraceB_posSemidef (ketbra_posSemidef _))
    (by rw [joint,ptraceB_trace,← ptraceA_trace,wave_kept,kept_trace hv,ht])

omit [DecidableEq K] [DecidableEq A] [DecidableEq R] in
theorem joint_pos (V : Matrix (A × B) K ℂ) (ψ : K × R → ℂ) : (joint V ψ).PosSemidef :=
  ptraceB_posSemidef (ketbra_posSemidef (wave V ψ))

theorem defect_distance (hv : Vᴴ * V = 1) (ψ : K × R → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    2 * (distance (joint_pos V ψ) (separate_pos (joint_pos V ψ)))^2 ≤
      defect V (ptraceB (ketbra ψ ψ)) := by
  rw [defect_eq hv]
  refine correlation (joint_pos V ψ) ?_
  rw [joint,ptraceB_trace,
    ← ptraceA_trace,wave_kept,kept_trace hv,ptraceB_trace,ketbra_trace,h]

/-- Finite, single-logical-factor entropy formula. Recovery also
fixes the erased marginal for arbitrary mixed input. -/
theorem entropy [Nonempty K] (hv : Vᴴ * V = 1) (h : Recovers V)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    vonNeumann 1 (kept V ρ) = vonNeumann 1 ρ + vonNeumann 1 (lost V ρ) := by
  obtain ⟨τ,hτ⟩ := (recovery hv).mp h
  have e : lost V ρ = τ := by rw [hτ ρ,ht,one_smul]
  obtain ⟨ψ,_,rfl⟩ := purification hp ht
  have h0 : defect V (ptraceB (ketbra ψ ψ)) = 0 := by
    rw [defect_eq hv,mutualInformation,sub_eq_zero,eq_comm]
    apply (vonNeumann_subadd_eq_iff _ one_pos (ptraceB_posSemidef (ketbra_posSemidef (wave V ψ)))
      (by rw [ptraceB_trace,← ptraceA_trace,wave_kept,kept_trace hv,ht])).mpr
    change joint V ψ = ptraceB (joint V ψ) ⊗ₖ ptraceA (joint V ψ)
    rw [joint_reference hv,joint_lost,e]
    exact joint_product hτ ψ
  exact (sub_eq_zero.mp h0).symm

end
end Theory.HolographicCode
