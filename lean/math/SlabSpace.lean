import math.FieldProducts

/-!
# Inserting a bounded slab in the scalar representation

Use the larger reflected space for taking products with a bounded
function. Only the incoming and outgoing states evolve. Both evolve
under the previously constructed scalar Hamiltonian.
-/
namespace Theory.SlabSpace
open BulkState PositiveTime ScalarTransfer UniformSpace
open ComplexOrbit

open scoped InnerProductSpace
noncomputable section
variable {t : ℝ}

structure Reflected {V : Type} [AddCommGroup V] [Module ℝ V]
    (c : PreInnerProductSpace.Core ℝ V) where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  j : V →ₗ[ℝ] H
  gram : ∀ x y, ⟪j x,j y⟫_ℝ = c.inner x y

attribute [instance] Reflected.norm Reflected.inner Reflected.complete

def completeReal {V : Type} [AddCommGroup V] [Module ℝ V]
    (c : PreInnerProductSpace.Core ℝ V) : Reflected c := by
  letI : PreInnerProductSpace.Core ℝ V := c
  letI : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  exact {
    H := Completion V
    j := (Completion.toComplₗᵢ : V →ₗᵢ[ℝ] Completion V).toLinearMap
    gram := fun x y => Completion.inner_coe x y }

open BulkPackets (clock)
open FieldProducts (Packet)

theorem clock_size (s : ℝ) : ForwardShift.Size 0 (clock s) := by
  obtain ⟨c,p⟩ := (ForwardShift.represents (s/2)).plus (ForwardShift.represents (s/2))
  refine ⟨c,?_⟩
  filter_upwards [p] with n h
  exact ⟨h.1,mul_nonneg (Nat.cast_nonneg _) (MassiveGreen.spacing_pos n).le⟩

end
end Theory.SlabSpace
