import FromAxioms.CoordinateChange

/-!
# Riemann curvature on an overlap

There are two cancellations. Commuting mixed partials removes derivatives
of the direction coefficients. Differentiating the change of frame then
cancels the derivatives of the basis against the two matrix products in
the curvature. This works for every connection.
-/

namespace FromAxioms.CoordinateChange.Overlap
noncomputable section
open Matrix Curvature

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}
    {δ : Fin n → Derivation ℝ A A} {D : Fin n → Derivation ℝ B B}
    (C : Overlap δ D)

/-- Transform the two direction indices, leaving the matrix indices alone. -/
def directions (R : Fin n → Fin n → Mat n A) (c d : Fin n) : Mat n B :=
  ∑ i, ∑ j, (C.J i c * C.J j d) • C.pull.mapMatrix (R i j)

variable (Γ : Fin n → Mat n A)

theorem along_deriv (c d : Fin n) :
    dMat (D c) (C.along Γ d) = (∑ j, D c (C.J j d) • C.pull.mapMatrix (Γ j)) +
      C.directions (fun i j => dMat (δ i) (Γ j)) c d := by
  simp only [along, dMat_sum, dMat_smul, Finset.sum_add_distrib, C.matrix_chain,
    Finset.smul_sum, smul_smul, directions]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem along_product (c d : Fin n) :
    C.along Γ c * C.along Γ d = C.directions (fun i j => Γ i * Γ j) c d := by
  rw [along, along, Matrix.sum_mul]
  simp only [directions, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem flip (R : Fin n → Fin n → Mat n A) (c d : Fin n) :
    C.directions R d c = C.directions (fun i j => R j i) c d := by
  unfold directions
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem along_curvature (c d : Fin n) :
    curvature D (C.along Γ) c d = C.directions (curvature δ Γ) c d := by
  rw [curvature, C.along_deriv, C.along_deriv, C.along_product, C.along_product,
    C.flip _ c d, C.flip (fun i j => Γ i * Γ j) c d]
  simp_rw [fun j => C.mixed j c d]
  simp only [directions, curvature, map_sub, map_add, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

theorem frame_deriv (c d : Fin n) :
    C.J * dMat (D c) (C.change Γ d) =
      dMat (D c) (dMat (D d) C.J) + dMat (D c) (C.along Γ d) * C.J +
      C.along Γ d * dMat (D c) C.J - dMat (D c) C.J * C.change Γ d := by
  have h := congrArg (dMat (D c)) (C.intertwine Γ d)
  rw [dMat_mul, dMat_add, dMat_mul] at h
  rw [eq_sub_iff_add_eq, add_comm, h, add_assoc]

theorem frame_product (c d : Fin n) :
    C.J * (C.change Γ c * C.change Γ d) =
    dMat (D c) C.J * C.change Γ d +
      C.along Γ c * (dMat (D d) C.J + C.along Γ d * C.J) := by
  rw [← mul_assoc, C.intertwine, add_mul, mul_assoc, C.intertwine]

theorem cancel (c d : Fin n) :
    C.J * curvature D (C.change Γ) c d = curvature D (C.along Γ) c d * C.J := by
  rw [curvature, mul_sub, mul_add, mul_sub, C.frame_deriv, C.frame_deriv, C.frame_product,
    C.frame_product, dMat_comm C.commute c d, curvature]
  noncomm_ring

/-- All four slots transform with the Jacobian or its inverse. -/
theorem riemann (c d : Fin n) :
    curvature D (C.change Γ) c d =
      C.K * C.directions (curvature δ Γ) c d * C.J := by
  rw [← C.along_curvature, mul_assoc, ← C.cancel, ← mul_assoc, C.left, one_mul]

theorem metric_riemann {g h : Mat n A} (hg : gᵀ = g) (hi : g * h = 1) (c d : Fin n) :
    curvature D (leviCivita D (C.low g) (C.high h)) c d =
      C.K * C.directions (curvature δ (leviCivita δ g h)) c d * C.J := by
  rw [C.connection hg hi, C.riemann]

end
end FromAxioms.CoordinateChange.Overlap
