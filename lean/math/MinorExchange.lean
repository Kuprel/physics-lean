import math.MatrixOscillator
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exchange of two differentiated matrix columns

The calculation uses independent matrix entries and ordinary
polynomial derivatives. Differentiating a column replaces it by a
coordinate vector. Exchanging two such vectors negates the result.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix Finset

abbrev Ring (N : ℕ) := Poly (Entry N)
abbrev Square (N : ℕ) := Matrix (Fin N) (Fin N) (Ring N)

def matrix (N : ℕ) : Square N := Matrix.of fun i j => X (i,j)
def principal (N : ℕ) : Ring N := (matrix N).det

variable {N : ℕ}

theorem prod_fixed {ι : Type} (x : Entry N) (s : Finset ι) (v : ι → Ring N)
    (h : ∀ j ∈ s, pderiv x (v j) = 0) :
    pderiv x (∏ j ∈ s, v j) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,pderiv_mul,h j (mem_insert_self _ _),
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    simp

theorem one_factor {ι : Type} [Fintype ι] [DecidableEq ι] (x : Entry N)
    (v w : ι → Ring N) (i : ι) (h : ∀ j, j ≠ i → pderiv x (v j) = 0)
    (e : w i = pderiv x (v i)) (b : ∀ j, j ≠ i → w j = v j) :
    pderiv x (∏ j, v j) = ∏ j, w j := by
  rw [← mul_prod_erase _ v (mem_univ i),← mul_prod_erase _ w (mem_univ i),
    pderiv_mul,prod_fixed x _ _ (fun j d => h j (mem_erase.mp d).1),e,mul_zero,add_zero]
  congr 1
  exact prod_congr rfl fun j d => (b j (mem_erase.mp d).1).symm

theorem replace (M : Square N) (i j : Fin N)
    (h : ∀ a b, b ≠ j → pderiv (i,j) (M a b) = 0) :
    pderiv (i,j) M.det = (M.updateCol j (fun a => pderiv (i,j) (M a j))).det := by
  rw [Matrix.det_apply',Matrix.det_apply',map_sum]
  apply sum_congr rfl
  intro σ _
  rw [pderiv_mul]
  have z : pderiv (i,j) ((↑(Equiv.Perm.sign σ):ℤ) : Ring N) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [z,zero_mul,zero_add]
  congr 1
  exact one_factor (i,j) _ _ j (fun _ d => h _ _ d)
    (by simp) (fun a d => by simp [d])

def basis (i : Fin N) : Fin N → Ring N := fun a => if a = i then 1 else 0

theorem first (i j : Fin N) :
    pderiv (i,j) (principal N) = ((matrix N).updateCol j (basis i)).det := by
  rw [principal,replace]
  · simp [matrix,pderiv_X,Pi.single_apply]; rfl
  intro a b d
  simp [matrix,pderiv_X,d]

theorem second (a b i j : Fin N) :
    pderiv (a,b) (pderiv (i,j) (principal N)) =
      if b = j then 0 else (((matrix N).updateCol j (basis i)).updateCol b (basis a)).det := by
  rw [first,replace]
  · by_cases d : b = j
    · subst b
      have t : (fun c => pderiv (a,j) (basis i c)) = (0 : Fin N → Ring N) := by
        ext c
        simp [basis,apply_ite (pderiv (a,j))]
      have z (M : Square N) : (M.updateCol j 0).det = 0 := by
        simpa using M.det_updateCol_smul j 0 (0 : Fin N → Ring N)
      simp only [updateCol_self,t,z,ite_true]
    simp [matrix,d,pderiv_X,Pi.single_apply]
    rfl
  intro c v d
  simp [updateCol_apply,matrix,basis,apply_ite (pderiv (a,b)),pderiv_X,d]

theorem exchange (a b i j : Fin N) :
    pderiv (a,b) (pderiv (i,j) (principal N)) =
      -pderiv (i,b) (pderiv (a,j) (principal N)) := by
  rw [second,second]
  by_cases d : b = j
  · simp [d]
  rw [ite_eq_right d,ite_eq_right d]
  let M := ((matrix N).updateCol j (basis a)).updateCol b (basis i)
  have e : ((matrix N).updateCol j (basis i)).updateCol b (basis a) =
      M.submatrix id (Equiv.swap b j) := by
    ext c v
    by_cases h : v = b
    · subst v
      simp [M,Ne.symm d]
    by_cases k : v = j
    · subst v
      simp [M,Ne.symm d]
    simp [M,h,k,Equiv.swap_apply_of_ne_of_ne h k]
  rw [e,det_permute',Equiv.Perm.sign_swap d]
  simp [M]

end
end Theory.MatrixOscillator.Minor
