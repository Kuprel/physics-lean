import math.EntanglementWedge

/-!
# Privacy of the complementary boundary

Exact reconstruction on B is equivalent to the complementary channel to
A factoring through the logical marginal X. The criterion uses arbitrary
matrices and so tests coherent, entangled inputs as well as products.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite QuantumCode ComplementRecovery
open scoped ComplexOrder Kronecker

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {V : Matrix (A × B) (X × Y) ℂ}

/-- The erased region can depend on X but cannot see how X is extended. -/
def Factors (V : Matrix (A × B) (X × Y) ℂ) : Prop :=
  ∀ ρ σ, ptraceB ρ = ptraceB σ → lost V ρ = lost V σ

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem exchange_lost (V : Matrix (A × B) (X × Y) ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    lost (exchange V) (exchange ρ) = kept V ρ := by
  rw [lost,exchange,exchange,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

omit [DecidableEq Y] [DecidableEq X] [DecidableEq A] [DecidableEq B] [Fintype A]
    [Fintype Y] in
theorem wire_product (V : Matrix (A × B) (X × Y) ℂ) (x z : X) (a b : A) :
    (block (wire V) (x,a))ᴴ * block (wire V) (z,b) =
      (star (amp X) * amp X) • (((block V a)ᴴ * block V b).submatrix (Prod.mk x) (Prod.mk z)) := by
  have e (i : X) (c : A) :
      block (wire V) (i,c) = amp X • (block V c).submatrix id (Prod.mk i) := rfl
  rw [e,e,conjTranspose_smul,conjTranspose_submatrix,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← submatrix_mul _ _ _ id _ Function.bijective_id]

variable [Nonempty X] [Nonempty Y]

/-- The Gram matrices of the erasure blocks belong to the X algebra. -/
theorem algebra_iff (hv : Vᴴ * V = 1) :
    Represents V ↔ ∀ a b, ∃ C : Matrix X X ℂ,
      (block V a)ᴴ * block V b = C ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← wire_iff,← criterion (wire_iso hv),erasure (wire_iso hv),exact_iff]
  let w := star (amp X) * amp X
  have hw : w ≠ 0 := mul_ne_zero (star_ne_zero.mpr amp_ne_zero) amp_ne_zero
  constructor
  · intro h a b
    choose c hc using h
    refine ⟨of fun x z => w⁻¹ * c (x,a) (z,b),?_⟩
    ext ⟨x,i⟩ ⟨z,j⟩
    have e := hc (x,a) (z,b)
    rw [wire_product] at e
    have d := congrArg (fun T => T i j) e
    simp only [Matrix.smul_apply,smul_eq_mul,submatrix_apply] at d
    rw [kronecker_apply,of_apply,mul_assoc,← d]
    exact (inv_mul_cancel_left₀ hw _).symm
  rintro h ⟨x,a⟩ ⟨z,b⟩
  obtain ⟨C,hC⟩ := h a b
  refine ⟨w * C x z,?_⟩
  rw [wire_product,hC]
  ext i j
  simp only [submatrix_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,w,mul_assoc]

omit [Nonempty X] [Nonempty Y] [DecidableEq A] [DecidableEq B] [Fintype X] in
theorem restrict_unit (x z : X) (i j : Y) :
    ptraceB (single (x,i) (z,j) (1 : ℂ)) =
      if i = j then single x z 1 else 0 := by
  ext a b
  by_cases hj : i = j
  · subst j
    simp [ptraceB_apply,single_apply,ite_and]
  simp [ptraceB_apply,single_apply,ite_and,hj,Ne.symm hj]

theorem privacy_iff (hv : Vᴴ * V = 1) : Represents V ↔ Factors V := by
  rw [algebra_iff hv]
  constructor
  · intro h ρ σ e
    ext a b
    obtain ⟨C,hC⟩ := h b a
    rw [lost_entry,lost_entry,hC,trace_mul_comm,trace_mul_comm _ σ,
      reduced_state_alice,reduced_state_alice,e]
  intro h a b
  obtain ⟨k⟩ := ‹Nonempty Y›
  refine ⟨of fun x z => lost V (single (z,k) (x,k) 1) b a,?_⟩
  ext ⟨x,i⟩ ⟨z,j⟩
  rw [← lost_unit,kronecker_apply,of_apply,Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,mul_one,h _ (single (z,k) (x,k) 1) (by simp [restrict_unit])]
  have zero : ptraceB (0 : Matrix (X × Y) (X × Y) ℂ) = 0 := by
    ext i j
    simp [ptraceB_apply]
  rw [ite_eq_right hij,mul_zero,h _ 0 (by rw [zero,restrict_unit,ite_eq_right (Ne.symm hij)])]
  simp [lost,ptraceB_apply]

omit [Nonempty X] [Nonempty Y] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    [DecidableEq Y] in
theorem slice_encode (V : Matrix (A × B) (X × Y) ℂ) (x : X) (ρ : Matrix Y Y ℂ) :
    V * (single x x 1 ⊗ₖ ρ) * Vᴴ = slice V x * ρ * (slice V x)ᴴ := by
  ext a b
  simp [Matrix.mul_apply,Fintype.sum_prod_type,single_apply,ite_and,slice,ite_mul]

theorem marginal (hv : Vᴴ * V = 1) (h : Represents (exchange V))
    (x : X) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    kept V ρ = kept (slice V x) (ptraceA ρ) := by
  let σ := single x x (1 : ℂ) ⊗ₖ ptraceA ρ
  have e : ptraceA ρ = ptraceA σ := by simp [σ,ptraceA_kronecker]
  have d := (privacy_iff (exchange_iso hv)).mp h (exchange ρ) (exchange σ) e
  rw [exchange_lost,exchange_lost] at d
  rw [d,kept,kept]
  unfold σ
  rw [slice_encode]

end
end Theory.HolographicCode
