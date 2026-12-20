import math.D3ClosedTest
import math.TraceHusimi

/-!
# Center subtraction is orthogonal projection

For any conjugation-invariant matrix polynomial, find its brane
diagram by the alternating expansion. Orthogonally projecting the
wave to the constrained brane sector implements the substitution
Z ↦ Z − tr(Z) I / N on the matrix side.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Submodule
open scoped InnerProductSpace

variable {N : ℕ}

theorem dictionary_for_class {f : MatrixOscillator.Poly (Entry N)} (h : ClassFunction f) :
    ∃! x : Table N, expand N x = radial f := by
  obtain ⟨x,e⟩ := (complete (radial f)).mpr (class_iff_alternating.mpr
    ⟨f,⟨h,rfl⟩,fun g hg => restrict_injective hg.1.invariant h.invariant
      (mul_right_cancel₀ (sea_ne N) hg.2)⟩)
  exact ⟨x,e,fun _ e' => faithful (e'.trans e.symm)⟩

theorem dictionary_for_diagram (x : Table N) :
    ∃! f, ClassFunction f ∧ radial f = expand N x :=
  class_iff_alternating.mp (antisymmetric x)

variable [NeZero N]

def remove (N : ℕ) : Waves N →L[ℂ] Space N := (sector N).orthogonalProjectionOnto

theorem shape_inner {f : MatrixOscillator.Poly (Entry N)} (h : ClassFunction f)
    {x : Table N} (e : expand N x = radial f) (y : constrained N) :
    ⟪inside N y,signal N x⟫_ℂ =
      ⟪matrixIn N (identify N y),matrixIn N ⟨center N f,center_mem h⟩⟫_ℂ := by
  apply mul_right_cancel₀ (show ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0 from
    mt inner_self_eq_zero.mp (sea_vector_ne N))
  refine (gram y.val x).trans ?_
  rw [← diagonal,e,radial_inner (singlet_invariant (identify N y).property) h.invariant]
  have d := center_overlap (identify N y).property 1 f
  rw [mul_one,mul_one] at d
  rw [d]
  rfl

theorem subtract {f : MatrixOscillator.Poly (Entry N)} (h : ClassFunction f)
    {x : Table N} (e : expand N x = radial f) :
    transform N (remove N (signal N x)) = matrixVector N ⟨center N f,center_mem h⟩ := by
  apply sub_eq_zero.mp
  apply ClosedImage.total (matrixIn N)
  intro a
  obtain ⟨y,rfl⟩ := (identify N).surjective a
  rw [inner_sub_right,sub_eq_zero]
  change ⟪matrixVector N (identify N y),transform N (remove N (signal N x))⟫_ℂ = _
  rw [← unitary_image,LinearIsometryEquiv.inner_map_map]
  rw [remove,inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact shape_inner h e y

end
end Theory.Giant.Sea
