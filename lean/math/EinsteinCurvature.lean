import math.EinsteinTrace

/-!
# Ricci contraction and the curvature remaining after contraction

Raise the second index, so the two antisymmetric pairs have types
(2,0) and (0,2). Contraction and the metric product then use only
Kronecker deltas, independent of signature and diagonalization.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

abbrev Four (n : ℕ) (A : Type*) := Fin n → Fin n → Fin n → Fin n → A

structure Alternating (K : Four n A) : Prop where
  left : ∀ a b c d, K a b c d = - K b a c d
  right : ∀ a b c d, K a b c d = - K a b d c

omit [Algebra ℝ A] in
theorem Alternating.sub {K L : Four n A} (h : Alternating K) (k : Alternating L) :
    Alternating (K-L) where
  left a b c d := by simp only [Pi.sub_apply,h.left a b c d,k.left a b c d]; abel
  right a b c d := by simp only [Pi.sub_apply,h.right a b c d,k.right a b c d]; abel

theorem Alternating.left_self {K : Four n A} (h : Alternating K) (a c d : Fin n) :
    K a a c d = 0 := Curvature.eq_zero_of_eq_neg (h.left a a c d)

theorem Alternating.right_self {K : Four n A} (h : Alternating K) (a b c : Fin n) :
    K a b c c = 0 := Curvature.eq_zero_of_eq_neg (h.right a b c c)

def contract (K : Four n A) : Mat n A := Matrix.of fun b d => ∑ a, K a b a d

omit [Algebra ℝ A] in
theorem contract_sub (K L : Four n A) : contract (K-L) = contract K - contract L := by
  ext b d
  simp [contract,Finset.sum_sub_distrib]

/-- The metric product in mixed indices, evaluated on one endomorphism. -/
def outer (B : Mat n A) : Four n A := fun a b c d =>
  (if a = c then B b d else 0) - (if b = c then B a d else 0) -
  (if a = d then B b c else 0) + (if b = d then B a c else 0)

omit [Algebra ℝ A] in
theorem outer_alternating (B : Mat n A) : Alternating (outer B) where
  left a b c d := by unfold outer; abel
  right a b c d := by unfold outer; abel

theorem contract_outer (B : Mat n A) :
    contract (outer B) = ((n : ℝ)-2) • B + B.trace • (1 : Mat n A) := by
  ext b d
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [contract,of_apply,outer,ite_true,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,← Finset.ite_sum_zero,Matrix.one_apply,
    sub_smul,Nat.cast_smul_eq_nsmul,two_smul,smul_eq_mul,mul_ite,mul_one,mul_zero,trace,diag_apply]
  abel

namespace Patch
variable (P : Patch n A)

/-- Components of the curvature with both of its first two indices raised. -/
def Riem : Four n A := fun a b c d =>
  (curvature P.δ P.connection c d * P.inv) a b

theorem raised_skew (c d : Fin n) :
    (curvature P.δ P.connection c d * P.inv)ᵀ = -(curvature P.δ P.connection c d * P.inv) := by
  have h := lowered_curvature_antisymm _ _ P.g P.commute P.symm P.compatible c d
  have e := congrArg (fun M => P.inv * M * P.inv) h
  rw [transpose_mul,P.symm,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,P.right,mul_one,← Matrix.mul_assoc,inverse_left _ _ P.right,one_mul] at e
  rw [transpose_mul,inverse_symm _ _ P.symm P.right]
  exact e

theorem pair_skew : Alternating P.Riem where
  left a b c d := by
    exact congrArg (fun M => M b a) (P.raised_skew c d)
  right a b c d := by
    rw [Riem,Riem,curvature_antisymm,Matrix.neg_mul,Matrix.neg_apply]

theorem ricci_contraction : contract P.Riem = P.inv * P.Ric := by
  have hi : P.inv.IsSymm := inverse_symm _ _ P.symm P.right
  ext b d
  simp only [contract,of_apply,Riem,Matrix.mul_apply,Ric,ricci,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hi.apply b i,mul_comm]

theorem scalar_contraction : (contract P.Riem).trace = P.R := by
  rw [ricci_contraction]
  exact P.tr_ric

theorem ricci_recovery : P.Ric = P.g * contract P.Riem := by
  rw [ricci_contraction,← Matrix.mul_assoc,P.right,one_mul]

theorem riemann_recovery (c d a b : Fin n) :
    curvature P.δ P.connection c d a b = ∑ i, P.Riem a i c d * P.g i b := by
  simp only [Riem,← Matrix.mul_apply,Matrix.mul_assoc,inverse_left _ _ P.right,mul_one]

end Patch
end
end Theory.EinsteinGeometry
