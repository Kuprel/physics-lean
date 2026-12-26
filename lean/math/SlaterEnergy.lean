import Mathlib
import math.Irreducible

/-!
# Finite-basis Slater determinant energy

A one-particle perturbation acts on every factor of the exterior product.
Its Slater overlap is the determinant of the matrix of occupied overlaps.
The first and mixed insertions extract the one-body and ordered two-body
densities. The factor of one half counts each unordered pair once.
-/
namespace Theory.SlaterEnergy
open Matrix
noncomputable section
variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

def density (U : Matrix n r ℂ) := U * Uᴴ

def overlap (U : Matrix n r ℂ) (X : Matrix n n ℂ) :=
  (Uᴴ * (1 + X) * U).det

theorem sylvester (U : Matrix n r ℂ) (h : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    overlap U X = (1 + X * density U).det := by
  rw [overlap, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, h, Matrix.mul_assoc,
    Matrix.det_one_add_mul_comm, Matrix.mul_assoc, density]

/-- Two independently weighted rank-one changes of the one-particle operator. -/
def insertions (i j k l : n) (x y : ℂ) : Matrix n n ℂ :=
  single j i x + single l k y

theorem minors (U : Matrix n r ℂ) (h : Uᴴ * U = 1)
    (i j k l : n) (x y : ℂ) :
    overlap U (insertions i j k l x y) =
      1 + x * density U i j + y * density U k l +
      x * y * (density U i j * density U k l - density U i l * density U k j) := by
  let A : Matrix n (Fin 2) ℂ := of fun a b =>
    if b = 0 then (if j = a then x else 0) else (if l = a then y else 0)
  let B : Matrix (Fin 2) n ℂ := of fun a b =>
    if a = 0 then density U i b else density U k b
  have hab : insertions i j k l x y * density U = A * B := by
    ext a b
    simp [insertions, add_mul, Matrix.mul_apply, A, B, Fin.sum_univ_two,
      single_apply, ite_and, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel]
  rw [sylvester U h, hab, det_one_add_mul_comm, det_fin_two]
  simp [Matrix.mul_apply, A, B, Matrix.one_apply, mul_ite]
  ring

def oneBody (U : Matrix n r ℂ) (i j : n) :=
  overlap U (insertions i j i j 1 0) - 1

def pair (U : Matrix n r ℂ) (i j k l : n) :=
  overlap U (insertions i j k l 1 1) - 1 - oneBody U i j - oneBody U k l

theorem oneBody_eq (U : Matrix n r ℂ) (h : Uᴴ * U = 1) (i j : n) :
    oneBody U i j = density U i j := by
  simp [oneBody, minors U h]

theorem direct_exchange (U : Matrix n r ℂ) (h : Uᴴ * U = 1) (i j k l : n) :
    pair U i j k l = density U i j * density U k l - density U i l * density U k j := by
  rw [pair, minors U h, oneBody_eq U h, oneBody_eq U h]
  ring

/-- The direct multiplication operator minus the exchange kernel. -/
def potential (W : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun P := diagonal (fun i => ∑ j, W i j * P j j) - of (fun i j => W i j * P i j)
  map_add' P Q := by
    ext i j
    by_cases h : i = j <;> simp [h, mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' z P := by
    ext i j
    by_cases h : i = j <;> simp [h, mul_left_comm _ z, ← Finset.mul_sum]
    ring

theorem potential_trace (W P Q : Matrix n n ℂ) :
    trace (potential W P * Q) =
      ∑ i, ∑ j, W i j * (P j j * Q i i - P i j * Q j i) := by
  simp only [potential, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, Matrix.sub_apply, trace,
    diag_apply, diagonal_mul]
  simp only [Matrix.mul_apply, of_apply, Finset.sum_mul,
    mul_sub, ← Finset.sum_sub_distrib, mul_assoc]

theorem symmetric (W : Matrix n n ℂ) (hw : Wᵀ = W) (P Q : Matrix n n ℂ) :
    trace (potential W P * Q) = trace (potential W Q * P) := by
  rw [potential_trace, potential_trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : W j i = W i j := congrArg (fun M => M i j) hw
  rw [hij]
  ring

def slater (H W : Matrix n n ℂ) (U : Matrix n r ℂ) :=
  (∑ i, ∑ j, H i j * oneBody U j i) + (1/2 : ℂ) * ∑ i, ∑ j, W i j * pair U i i j j

def energy (H W P : Matrix n n ℂ) :=
  trace (H * P) + (1/2 : ℂ) * trace (potential W P * P)

theorem hartree_fock (H W : Matrix n n ℂ) (U : Matrix n r ℂ) (h : Uᴴ * U = 1) :
    slater H W U = energy H W (density U) := by
  rw [energy, potential_trace]
  simp only [slater, oneBody_eq U h, direct_exchange U h, trace, diag_apply, Matrix.mul_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end
end Theory.SlaterEnergy
