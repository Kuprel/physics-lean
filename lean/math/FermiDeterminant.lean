import math.CoordinateTaylor

/-!
# Alternants with arbitrary occupation numbers

Keep the column order fixed when an orbital is excited. Moving a
particle through occupied levels then carries its fermionic sign
automatically. A repeated occupation makes the determinant zero.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Matrix

namespace Slater
variable {n : ℕ}

abbrev Levels (n : ℕ) := Fin n → ℕ

def base (n : ℕ) : Levels n := Fin.val
def table (s : Levels n) : Matrix (Fin n) (Fin n) (Poly (Fin n)) :=
  Matrix.of fun i j => X i ^ s j

def det (s : Levels n) := (table s).det

theorem table_apply (s : Levels n) (i j : Fin n) : table s i j = X i ^ s j := rfl

theorem ground_det (n : ℕ) : det (base n) = sea n := by
  suffices table (base n) = orbitals n from congrArg Matrix.det this
  ext i j : 1
  simp [table_apply,base,orbitals,vandermonde_apply]

theorem anti (s : Levels n) : Alternating (det s) := by
  intro σ
  rw [det, AlgHom.map_det, ← Matrix.det_permute]
  congr 1
  ext i j : 1
  simp [table_apply]

theorem permute (s : Levels n) (σ : Equiv.Perm (Fin n)) :
    det (s ∘ σ) = Equiv.Perm.sign σ * det s := by
  rw [det,det,← Matrix.det_permute']
  rfl

theorem exchange (s : Levels n) {i j : Fin n} (h : i ≠ j) :
    det (s ∘ Equiv.swap i j) = -det s := by
  rw [permute,Equiv.Perm.sign_swap h]
  simp

theorem collision {s : Levels n} {i j : Fin n} (h : i ≠ j) (e : s i = s j) : det s = 0 :=
  Matrix.det_zero_of_column_eq h (fun k => by rw [table_apply,table_apply,e])

def move (p : ℕ) (j : Fin n) : Levels n := Function.update (base n) j (j.val+p)
def excited (p : ℕ) (j : Fin n) := det (move p j)

@[simp] theorem same (p : ℕ) (j : Fin n) : move p j j = j.val+p := by simp [move]

theorem other {i j : Fin n} (p : ℕ) (h : i ≠ j) : move p j i = i.val :=
  Function.update_of_ne h _ _

theorem blocked {p : ℕ} (hp : 0 < p) {j : Fin n} (h : j.val+p < n) : excited p j = 0 := by
  let i : Fin n := ⟨j.val+p,h⟩
  have e : i ≠ j := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
  exact collision e (by rw [other p e,same])

theorem allowed {p : ℕ} {j : Fin n} (h : n ≤ j.val+p) : Function.Injective (move p j) := by
  intro u v e
  by_cases hu : u = j
  · by_contra ne
    subst u
    rw [same,other p (Ne.symm ne)] at e
    omega
  by_cases hv : v = j
  · subst v
    rw [other p hu,same] at e
    omega
  rw [other p hu,other p hv] at e
  exact Fin.ext e

end Slater
end
end Theory.MatrixOscillator
