import FromAxioms.Curvature

/-!
# Changing coordinates on a metric patch

Write the old coordinates as functions x of the new ones. A scalar field
is pulled back by composition. The only data concerning derivatives are
commutation in the new coordinates and the scalar chain rule. In particular
the transformation law for the connection is a conclusion.

The convention is J i c = ∂xⁱ/∂yᶜ and K = J⁻¹. Both matrices may vary
from point to point.
-/

namespace FromAxioms.CoordinateChange
noncomputable section
open Matrix Curvature

abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}

def jac (D : Fin n → Derivation ℝ B B) (x : Fin n → B) : Mat n B :=
  fun i c => D c (x i)

structure Overlap (δ : Fin n → Derivation ℝ A A) (D : Fin n → Derivation ℝ B B) where
  pull : A →ₐ[ℝ] B
  x : Fin n → B
  K : Mat n B
  inv : jac D x * K = 1
  commute : Commuting D
  chain : ∀ c f, D c (pull f) = ∑ i, jac D x i c * pull (δ i f)

namespace Overlap
variable {δ : Fin n → Derivation ℝ A A} {D : Fin n → Derivation ℝ B B}
    (C : Overlap δ D)

abbrev J := jac D C.x

theorem left : C.K * C.J = 1 := mul_eq_one_comm.mp C.inv

theorem mixed (i c d : Fin n) : D c (C.J i d) = D d (C.J i c) :=
  C.commute c d (C.x i)

theorem matrix_chain (c : Fin n) (M : Mat n A) :
    dMat (D c) (C.pull.mapMatrix M) =
    ∑ i, C.J i c • C.pull.mapMatrix (dMat (δ i) M) := by
  ext a b
  rw [Matrix.sum_apply]
  exact C.chain c (M a b)

def low (g : Mat n A) : Mat n B := C.Jᵀ * C.pull.mapMatrix g * C.J
def high (h : Mat n A) : Mat n B := C.K * C.pull.mapMatrix h * C.Kᵀ

theorem symmetric {g : Mat n A} (hg : gᵀ = g) : (C.low g)ᵀ = C.low g := by
  have h : (C.pull.mapMatrix g)ᵀ = C.pull.mapMatrix g :=
    show C.pull.mapMatrix gᵀ = _ from congrArg C.pull.mapMatrix hg
  rw [low, transpose_mul, transpose_mul, transpose_transpose, h, mul_assoc]

theorem inverse {g h : Mat n A} (hi : g * h = 1) : C.low g * C.high h = 1 := by
  have e : C.Jᵀ * C.Kᵀ = 1 := by rw [← transpose_mul, C.left, transpose_one]
  have i : C.J * C.K = 1 := C.inv
  rw [low, high, ← mul_assoc, ← mul_assoc, mul_assoc _ C.J, i, mul_one,
    mul_assoc _ (C.pull.mapMatrix g), ← map_mul, hi, map_one, mul_one, e]

/-- The part obtained by changing only the direction of differentiation. -/
def along (Γ : Fin n → Mat n A) (c : Fin n) : Mat n B :=
  ∑ i, C.J i c • C.pull.mapMatrix (Γ i)

/-- The proposed coefficients include the derivative of the moving basis. -/
def change (Γ : Fin n → Mat n A) (c : Fin n) : Mat n B :=
  C.K * (dMat (D c) C.J + C.along Γ c * C.J)

theorem intertwine (Γ : Fin n → Mat n A) (c : Fin n) :
    C.J * C.change Γ c = dMat (D c) C.J + C.along Γ c * C.J := by
  rw [change, ← mul_assoc, show C.J * C.K = 1 from C.inv, one_mul]

theorem torsion {Γ : Fin n → Mat n A} (ht : TorsionFree Γ) : TorsionFree (C.change Γ) := by
  intro c a b
  simp only [change, Matrix.mul_apply, Matrix.add_apply, dMat_apply, along, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C.mixed k c b]
  congr 2
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  ring

theorem along_compatible {Γ : Fin n → Mat n A} {g : Mat n A} (hc : Compatible δ Γ g)
    (c : Fin n) :
    dMat (D c) (C.pull.mapMatrix g) =
      (C.along Γ c)ᵀ * C.pull.mapMatrix g + C.pull.mapMatrix g * C.along Γ c := by
  rw [C.matrix_chain, along, transpose_sum, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i, map_add, map_mul, map_mul, smul_add, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rfl

theorem compatible {Γ : Fin n → Mat n A} {g : Mat n A} (hc : Compatible δ Γ g) :
    Compatible D (C.change Γ) (C.low g) := by
  intro c
  rw [low, dMat_mul, dMat_mul, dMat_transpose, C.along_compatible hc, ← mul_assoc,
    ← mul_assoc, ← transpose_mul, C.intertwine, mul_assoc _ C.J, C.intertwine,
    transpose_add, transpose_mul]
  noncomm_ring

/-- Christoffel symbols computed from the new metric have the Hessian term. -/
theorem connection {g h : Mat n A} (hg : gᵀ = g) (hi : g * h = 1) :
    leviCivita D (C.low g) (C.high h) = C.change (leviCivita δ g h) := by
  funext c
  exact (leviCivita_unique D _ _ _ (C.symmetric hg) (C.inverse hi)
    (C.torsion (leviCivita_torsion_free δ g h hg))
    (C.compatible (leviCivita_compatible δ g h hg hi)) c).symm

end Overlap

end
end FromAxioms.CoordinateChange
