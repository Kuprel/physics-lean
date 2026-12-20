import math.D3Weights

/-!
# The center constraint on signed brane jumps

The definition of the finite space is one simultaneous cancellation
condition on all signed falls. Compare its completion in the brane
norm with the closure of invariant traceless matrix polynomials.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock ClosedImage
open scoped InnerProductSpace Classical

variable {N : ℕ}

theorem constraint (x : Table N) : x ∈ constrained N ↔ expand N x ∈ relative N := by
  refine ⟨fun h => ⟨antisymmetric x,(centered _).mpr ?_⟩,fun h => ?_⟩
  · rw [← fall_formula,show fall N 1 x = 0 from h,map_zero]
  change fall N 1 x = 0
  exact faithful (by rw [fall_formula,(centered _).mp h.2,map_zero])

theorem ket_constraint (a : Diagram N) :
    ket a ∈ constrained N ↔ a = zeroIndex positiveCharge := by
  rw [constraint,expand_ket,center_test]

def solve (N : ℕ) : constrained N ≃ₗ[ℂ] relative N :=
  LinearEquiv.ofBijective
    ((expand N).restrict (p := constrained N) (q := relative N) fun x => (constraint x).mp)
    ⟨fun _ _ e => Subtype.ext (faithful (congrArg Subtype.val e)),fun p => by
      obtain ⟨x,d⟩ := (complete p.val).mpr p.property.1
      exact ⟨⟨x,(constraint x).mpr (d.symm ▸ p.property)⟩,Subtype.ext d⟩⟩

def identify (N : ℕ) : constrained N ≃ₗ[ℂ] singlets N :=
  (solve N).trans (correspondence N).symm

theorem diagonal (x : constrained N) : radial (identify N x).val = expand N x.val := by
  rw [identify,LinearEquiv.trans_apply,← correspondence_apply,LinearEquiv.apply_symm_apply]
  rfl

abbrev Waves (N : ℕ) := States (positiveCharge (N := N))

def inside (N : ℕ) : constrained N →ₗ[ℂ] Waves N := (signal N).comp (constrained N).subtype
abbrev Space (N : ℕ) := ↥(space (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N))
def vector (N : ℕ) := put (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N)

theorem compare (x y : constrained N) : ⟪inside N x,inside N y⟫_ℂ =
    ⟪matrixIn N (identify N x),matrixIn N (identify N y)⟫_ℂ := by
  apply mul_right_cancel₀ (show ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0 from
    mt inner_self_eq_zero.mp (sea_vector_ne N))
  refine (gram x.val y.val).trans ?_
  rw [← diagonal,← diagonal,
    radial_inner (singlet_invariant (identify N x).property) (singlet_invariant (identify N y).property)]
  rfl

def transform (N : ℕ) :=
  (ClosedImage.lift (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N) (matrixIn N) (identify N) compare).exists.choose

theorem unitary_image (x : constrained N) :
    transform N (vector N x) = matrixVector N (identify N x) := by
  have e := (ClosedImage.lift (V := ↥(constrained N)) (H := ↥(Waves N)) (inside N)
    (matrixIn N) (identify N) compare).exists.choose_spec x
  unfold transform vector matrixVector
  exact e

def origin (N : ℕ) : constrained N :=
  ⟨ket (zeroIndex positiveCharge),(ket_constraint _).mpr rfl⟩

def groundState (N : ℕ) := vector N (origin N)

theorem empty_image (N : ℕ) : (groundState N).val = vacuum positiveCharge := by
  change signal N (ket (zeroIndex positiveCharge)) = _
  rw [signal_ket,magnitude,rest,div_self (positive_product _).ne',Real.sqrt_one,
    Complex.ofReal_one,one_smul]
  rfl

theorem identify_empty (N : ℕ) : identify N (origin N) = 1 := by
  apply (correspondence N).injective
  apply Subtype.ext
  rw [correspondence_apply,diagonal]
  change expand N (ket (zeroIndex positiveCharge)) = radial (1 : MatrixOscillator.Poly (Entry N))
  rw [expand_ket,state,rest,ground_det]
  simp [radial]

theorem empty_match (N : ℕ) : transform N (groundState N) = empty N := by
  rw [groundState,unitary_image,identify_empty]
  rfl

end
end Theory.Giant.Sea
