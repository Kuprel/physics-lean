import FromAxioms.KadisonWigner
import FromAxioms.TwoQubitGroup

/-!
# Unitary actions on a set of preparations

The map from matrices to preparations can be any chart. Implementation is
tested only on the specified domain. In particular it is unchanged by a
phase and independent of the extension of a map outside its physical domain.
-/

namespace FromAxioms.UnitaryActions
open Matrix KadisonWigner StateAutomorphisms
open Complex (I)
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem adj_unitary {U : M} (hu : Uᴴ * U = 1) : Uᴴᴴ * Uᴴ = 1 := by
  rw [conjTranspose_conjTranspose, mul_eq_one_comm]; exact hu

theorem unitary_mul {U V : M} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ, hu, mul_one, hv]

theorem conj_mem {U A : M} (hu : Uᴴ * U = 1) (ha : A ∈ densities ι) :
    conjN U A ∈ densities ι := auto_mem (conjN_onto hu) ha

omit [DecidableEq ι] in
theorem trans_mem {A : M} (ha : A ∈ densities ι) : Aᵀ ∈ densities ι :=
  ⟨ha.1.transpose, (trace_transpose A).trans ha.2⟩

omit [DecidableEq ι] in
theorem phase_eq {c : ℂ} (hc : ‖c‖ = 1) (U : M) : conjN (c • U) = conjN U := by
  refine LinearMap.ext fun A => ?_
  rw [conjN_apply, conjN_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm c, Complex.star_def, Complex.conj_mul', hc]
  simp

theorem conj_mul {U : M} (hu : Uᴴ * U = 1) (A B : M) :
    conjN U (A * B) = conjN U A * conjN U B := by
  simp only [conjN_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hu, one_mul]

theorem conj_trace {U : M} (hu : Uᴴ * U = 1) (A : M) : (conjN U A).trace = A.trace := by
  rw [conjN_apply, trace_mul_cycle, hu, one_mul]

theorem triple_trace {U : M} (hu : Uᴴ * U = 1) (A B C : M) :
    (conjN U A * conjN U B * conjN U C).trace = (A * B * C).trace := by
  rw [← conj_mul hu, ← conj_mul hu, conj_trace hu]

omit [DecidableEq ι] in
theorem triple_transpose (A B C : M) :
    (Aᵀ * Bᵀ * Cᵀ).trace = (C * B * A).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, transpose_transpose, Matrix.mul_assoc]

theorem exp_unitary {A : M} (ha : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • (I • A)))ᴴ * NormedSpace.exp ((t : ℂ) • (I • A)) = 1 := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_smul, ha.eq,
    show star I = -I from Complex.conj_I, Complex.star_def, Complex.conj_ofReal,
    neg_smul, smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((t : ℂ) • (I • A))).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem exp_conjugate {U : M} (hu : Uᴴ * U = 1) (A : M) :
    NormedSpace.exp (conjN U A) = conjN U (NormedSpace.exp A) := by
  have h : IsUnit U := ⟨⟨U,Uᴴ,mul_eq_one_comm.mp hu,hu⟩,rfl⟩
  have he : U⁻¹ = Uᴴ := inv_eq_right_inv (mul_eq_one_comm.mp hu)
  rw [conjN_apply, conjN_apply, ← he, Matrix.exp_conj _ _ h]

/-- The unitary gates whose action is physically available on a given state set. -/
def gates (S : Set M) (G : Set (M → M)) (hid : id ∈ G)
    (hmul : ∀ f ∈ G, ∀ g ∈ G, f ∘ g ∈ G) : Submonoid M where
  carrier := {U | Uᴴ * U = 1 ∧ Set.MapsTo (conjN U) S S ∧
    ∃ f ∈ G, Set.EqOn f (conjN U) S}
  one_mem' := ⟨by simp, fun A ha => by rwa [conjN_one], id, hid, fun A _ => (conjN_one A).symm⟩
  mul_mem' := by
    rintro U V ⟨hu,hs,f,hf,he⟩ ⟨hv,ht,g,hg,hg'⟩
    refine ⟨unitary_mul hu hv, fun A ha => ?_, f ∘ g, hmul f hf g hg, fun A ha => ?_⟩
    · rw [conjN_mul]; exact hs (ht ha)
    · rw [Function.comp_apply, hg' ha, he (ht ha), conjN_mul]

end
end FromAxioms.UnitaryActions

