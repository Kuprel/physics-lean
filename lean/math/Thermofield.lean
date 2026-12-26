import math.KMSFinite
import math.Entanglement

/-!
# The finite thermofield double

The two energy bases are paired using the transpose convention. The
positive square roots of the Gibbs probabilities give a unit vector.
Either marginal is thermal. Acting on one side is equivalent, on this
vector, to acting on the other side after a half-strip shift and a
transpose. This statement about finite matrices also covers repeated
energy levels.
-/
namespace Theory.Thermofield
noncomputable section
open Matrix Universal Composite KMSFinite
open scoped ComplexOrder Kronecker

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] (E : K → ℝ) (β : ℝ)

def amplitude (i : K) : ℝ :=
  Real.exp (-(E i * β) / 2) / Real.sqrt (Thermal.partition E 1 β⁻¹)

def pair (x : K × K) : ℂ := if x.1 = x.2 then ↑(amplitude E β x.1) else 0

omit [DecidableEq K] in
theorem amplitude_pos (i : K) : 0 < amplitude E β i :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos_of_pos (Thermal.partition_pos _ _ _))

omit [DecidableEq K] in
theorem amplitude_sq (i : K) :
    amplitude E β i ^ 2 = Thermal.gibbs E 1 β⁻¹ i := by
  rw [amplitude,div_pow,Real.sq_sqrt (Thermal.partition_pos _ _ _).le,
    sq,← Real.exp_add,Thermal.gibbs,one_mul,div_inv_eq_mul]
  congr 2
  ring

theorem left : ptraceB (ketbra (pair E β) (pair E β)) = gibbs E β := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [ptraceB_apply,ketbra_apply,pair,gibbs,Thermal.density,
      ← Complex.ofReal_pow,← sq,amplitude_sq]
  simp [ptraceB_apply,ketbra_apply,pair,gibbs,Thermal.density,e,Ne.symm e]

theorem right : ptraceA (ketbra (pair E β) (pair E β)) = gibbs E β := by
  rw [← left]
  ext i j
  have flip (i k : K) : pair E β (i,k) = pair E β (k,i) := by
    by_cases e : i = k <;> simp [pair,e,eq_comm]
  rw [ptraceA_apply,ptraceB_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [ketbra_apply,ketbra_apply,flip k i,flip k j]

theorem norm : star (pair E β) ⬝ᵥ pair E β = 1 := by
  rw [← ketbra_trace,← ptraceB_trace,left]
  exact (Thermal.density_state _ _ _).2

theorem thermal (hb : 0 < β) :
    KMS E β (ptraceB (ketbra (pair E β) (pair E β))) ∧
      KMS E β (ptraceA (ketbra (pair E β) (pair E β))) := by
  rw [left,right]
  exact ⟨gibbs_kms E β hb,gibbs_kms E β hb⟩

def mirror (X : Mat K) := (evolve E β (1/2) X)ᵀ

omit [DecidableEq K] [Nonempty K] in
private theorem shift (i j : K) :
    (amplitude E β i : ℂ) * Complex.exp (((E i - E j) * β : ℝ) * (1/2 : ℂ)) =
      amplitude E β j := by
  have e : (((E i - E j) * β : ℝ) : ℂ) * (1/2 : ℂ) = (((E i-E j)*β/2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e,← Complex.ofReal_exp,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [amplitude,amplitude,div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

omit [Nonempty K] in
theorem left_action (X : Mat K) (ψ : K × K → ℂ) (i j : K) :
    ((X ⊗ₖ (1 : Mat K)) *ᵥ ψ) (i,j) = ∑ r, X i r * ψ (r,j) := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

omit [Nonempty K] in
theorem right_action (Y : Mat K) (ψ : K × K → ℂ) (i j : K) :
    (((1 : Mat K) ⊗ₖ Y) *ᵥ ψ) (i,j) = ∑ r, Y j r * ψ (i,r) := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

/-- Each operator has exactly one mirror on this vector. The transpose
is that of the chosen energy basis. -/
theorem mirror_iff (X Y : Mat K) :
    (X ⊗ₖ (1 : Mat K)) *ᵥ pair E β = ((1 : Mat K) ⊗ₖ Y) *ᵥ pair E β ↔ Y = mirror E β X := by
  have a (i j : K) :
      ((X ⊗ₖ (1 : Mat K)) *ᵥ pair E β) (i,j) =
        mirror E β X j i * amplitude E β i := by
    rw [left_action]
    simp only [pair,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      mirror,transpose_apply,evolve,of_apply]
    rw [← shift E β i j]
    ring
  have b (i j : K) : (((1 : Mat K) ⊗ₖ Y) *ᵥ pair E β) (i,j) = Y j i * amplitude E β i := by
    rw [right_action]
    simp [pair]
  constructor
  · intro h
    ext j i
    apply mul_right_cancel₀ (show (amplitude E β i : ℂ) ≠ 0 by exact_mod_cast (amplitude_pos E β i).ne')
    rw [← a,← b,h]
  intro h
  funext ⟨i,j⟩
  rw [a,b,h]


omit [DecidableEq K] [Fintype K] [Nonempty K] in
theorem twice (X : Mat K) : mirror E β (mirror E β X) = X := by
  ext i j
  simp only [mirror,evolve,transpose_apply,of_apply]
  rw [← mul_assoc,← Complex.exp_add,show (((E j-E i)*β : ℝ) : ℂ) * (1/2 : ℂ) +
    (((E i-E j)*β : ℝ) : ℂ) * (1/2 : ℂ) = 0 by push_cast; ring,Complex.exp_zero,one_mul]

omit [DecidableEq K] [Nonempty K] in
theorem reverse_order (X Y : Mat K) :
    mirror E β (X * Y) = mirror E β Y * mirror E β X := by
  ext i j
  simp only [mirror,evolve,transpose_apply,of_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,← Complex.exp_add]
  have e : (((E k-E i)*β : ℝ) : ℂ) * (1/2 : ℂ) +
      (((E j-E k)*β : ℝ) : ℂ) * (1/2 : ℂ) = (((E j-E i)*β : ℝ) : ℂ) * (1/2 : ℂ) := by
    push_cast
    ring
  rw [e,mul_comm (Y k i)]

/-- The energy difference of the two copies annihilates the state. -/
theorem balanced :
    (StrongSubadditivity.diagR E ⊗ₖ (1 : Mat K) -
      (1 : Mat K) ⊗ₖ StrongSubadditivity.diagR E) *ᵥ pair E β = 0 := by
  rw [sub_mulVec,sub_eq_zero,mirror_iff]
  ext i j
  by_cases h : i = j <;>
    simp [mirror,evolve,StrongSubadditivity.diagR,h,Ne.symm,diagonal_apply]

/-- All mirror relations fix the line of the thermofield double. -/
theorem unique {ψ : K × K → ℂ} (h : ∀ X : Mat K,
    (X ⊗ₖ (1 : Mat K)) *ᵥ ψ = ((1 : Mat K) ⊗ₖ mirror E β X) *ᵥ ψ) :
    ∃ c : ℂ, ψ = c • pair E β := by
  obtain ⟨i⟩ := ‹Nonempty K›
  have hn : (amplitude E β i : ℂ) ≠ 0 := by exact_mod_cast (amplitude_pos E β i).ne'
  refine ⟨ψ (i,i) / amplitude E β i,?_⟩
  funext ⟨j,k⟩
  have e := congrFun (h (Matrix.single i j 1)) (i,k)
  rw [left_action,right_action] at e
  rw [Pi.smul_apply,smul_eq_mul,pair]
  by_cases hk : j = k
  · subst k
    simp [single_apply,mirror,evolve] at e
    rw [ite_eq_left rfl,e,← shift E β i j]
    field_simp
    push_cast
    ring
  simp [single_apply,mirror,evolve,hk] at e
  rw [ite_eq_right hk,mul_zero,e]

/-- Conversely, two-sided correlations of the pure state evaluate the
one-sided thermal two-point function halfway across its analytic strip. -/
theorem two_point (z : ℂ) (X Y : Mat K) :
    (ketbra (pair E β) (pair E β) * (evolve E β z X ⊗ₖ Yᵀ)).trace =
      F E β (gibbs E β) X Y (z + 1/2) := by
  let U := evolve E β z X
  let T := evolve E β (z + 1/2) X
  have shiftX : mirror E β U = Tᵀ := by
    ext i j
    simp only [mirror,U,T,evolve,transpose_apply,of_apply]
    rw [← mul_assoc,← Complex.exp_add,mul_add,add_comm]
  have same : (U ⊗ₖ Yᵀ) *ᵥ pair E β = ((1 : Mat K) ⊗ₖ (T * Y)ᵀ) *ᵥ pair E β := by
    have a := (mirror_iff E β U (mirror E β U)).mpr rfl
    rw [show U ⊗ₖ Yᵀ = ((1 : Mat K) ⊗ₖ Yᵀ) * (U ⊗ₖ (1 : Mat K)) by
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one],← mulVec_mulVec,a,shiftX,
      mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,transpose_mul]
  have expect (M : Mat (K × K)) :
      (ketbra (pair E β) (pair E β) * M).trace = star (pair E β) ⬝ᵥ (M *ᵥ pair E β) := by
    rw [trace_mul_comm,ketbra,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rw [expect,same,← expect,reduced_state,right]
  simp only [F,T,Matrix.mul_assoc,gibbs,Thermal.density,trace,diag_apply,diagonal_mul,transpose_apply]


/-- Normalization removes the scalar freedom in the density matrix. -/
theorem unique_state {ψ : K × K → ℂ} (unit : star ψ ⬝ᵥ ψ = 1)
    (h : ∀ X : Mat K,
      (X ⊗ₖ (1 : Mat K)) *ᵥ ψ = ((1 : Mat K) ⊗ₖ mirror E β X) *ᵥ ψ) :
    ketbra ψ ψ = ketbra (pair E β) (pair E β) := by
  obtain ⟨c,rfl⟩ := unique E β h
  rw [star_smul,smul_dotProduct,dotProduct_smul,norm,smul_eq_mul,smul_eq_mul,mul_one] at unit
  ext i j
  rw [ketbra_apply,ketbra_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,star_mul]
  calc
    _ = star c * c * (pair E β i * star (pair E β j)) := by ring
    _ = _ := by rw [unit,one_mul]

end
end Theory.Thermofield
