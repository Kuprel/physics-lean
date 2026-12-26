import math.EuclideanGamma

/-!
# Squaring a Euclidean Dirac operator

In a normal orthonormal frame the diagonal part of the covariant Hessian
gives the rough Laplacian. All off-diagonal entries contribute only
through curvature. Auxiliary columns accommodate an arbitrary twist.
-/
namespace Theory.QEDLoop
open QEDScattering (SpinMatrix)
open Matrix
noncomputable section

theorem square_gamma (i : Fin 4) : γ i * γ i = 1 := by
  have h := clifford i i
  rw [ite_eq_left rfl,two_smul] at h
  apply smul_right_injective SpinMatrix (two_ne_zero' ℂ)
  simpa only [two_smul] using h

theorem reverse_gamma {i j : Fin 4} (h : i ≠ j) : γ j * γ i = -(γ i * γ j) :=
  eq_neg_of_add_eq_zero_left ((clifford j i).trans (ite_eq_right h.symm))

theorem split_square {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) +
      ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have e (i j : Fin 4) : f i j = (if i = j then f i i else 0) +
      ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne.symm,not_lt.mpr h.le]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i i else 0) +
        ((if i < j then f i j else 0) + (if j < i then f i j else 0))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
    _ = _ := by
      have h (i j : Fin 4) : (if i < j then f i j + f j i else 0) =
          (if i < j then f i j else 0) + (if i < j then f j i else 0) := by split <;> simp
      simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]

variable {K : Type*}
abbrev Bundle (K : Type*) := Matrix (Fin 4) K ℂ

def contracted (H : Fin 4 → Fin 4 → Bundle K) :=
  ∑ i, ∑ j, γ i * (γ j * H i j)

def twist (R : Fin 4 → Fin 4 → Bundle K) :=
  ∑ i, ∑ j, if i < j then γ i * γ j * R i j else 0

theorem square_at (H R : Fin 4 → Fin 4 → Bundle K)
    (h : ∀ i j, i < j → H i j - H j i = R i j) :
    contracted H = (∑ i, H i i) + twist R := by
  unfold contracted twist
  rw [split_square]
  simp only [← Matrix.mul_assoc,square_gamma,Matrix.one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i hij
    rw [reverse_gamma hij.ne, Matrix.neg_mul, ← sub_eq_add_neg,← Matrix.mul_sub,h _ _ hij]
  · rfl

end
end Theory.QEDLoop
