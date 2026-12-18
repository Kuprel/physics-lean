import math.EinsteinCurvature

/-!
# Splitting off the Weyl tensor

In dimensions at least three there is only one way to subtract a
metric product from the curvature and leave zero contraction. The
proof uses division only by nonzero real scalars, so works for the
full algebra of smooth functions.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

theorem trace_unit (a : A) :
    (a • (1 : Mat n A)).trace = (n : ℝ) • a := by
  rw [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_comm]

theorem trace_outer (B : Mat n A) :
    (contract (outer B)).trace = (2 * (n - 1 : ℝ)) • B.trace := by
  rw [contract_outer,trace_add,trace_smul,trace_unit,← add_smul]
  congr 1
  ring

def schouten (M : Mat n A) : Mat n A :=
  ((n : ℝ)-2)⁻¹ • (M - ((2 * ((n : ℝ)-1))⁻¹ • M.trace) • (1 : Mat n A))

private theorem ne_two (hn : 3 ≤ n) : (n : ℝ) - 2 ≠ 0 := by
  have h : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private theorem ne_twice (hn : 3 ≤ n) : 2 * ((n : ℝ) - 1) ≠ 0 := by
  have h : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

theorem schouten_trace (hn : 3 ≤ n) (M : Mat n A) :
    (schouten M).trace = (2 * ((n : ℝ)-1))⁻¹ • M.trace := by
  rw [schouten,trace_smul,trace_sub,trace_unit,smul_smul]
  nth_rw 1 [← one_smul ℝ M.trace]
  rw [← sub_smul,smul_smul]
  congr 1
  have h := ne_two hn
  have h' := right_ne_zero_of_mul (ne_twice hn)
  field_simp
  ring

theorem outer_schouten (hn : 3 ≤ n) (M : Mat n A) : contract (outer (schouten M)) = M := by
  rw [contract_outer,schouten_trace hn,schouten,smul_inv_smul₀ (ne_two hn),sub_add_cancel]

theorem schouten_outer (hn : 3 ≤ n) (B : Mat n A) : schouten (contract (outer B)) = B := by
  rw [schouten,trace_outer,inv_smul_smul₀ (ne_twice hn),contract_outer,
    add_sub_cancel_right,inv_smul_smul₀ (ne_two hn)]

def residual (K : Four n A) := K - outer (schouten (contract K))

theorem residual_traceless (hn : 3 ≤ n) (K : Four n A) : contract (residual K) = 0 := by
  rw [residual,contract_sub,outer_schouten hn,sub_self]

theorem residual_unique (hn : 3 ≤ n) (K : Four n A) :
    ∃! p : Mat n A × Four n A, K = outer p.1 + p.2 ∧ contract p.2 = 0 := by
  refine ⟨(schouten (contract K),residual K),⟨(add_sub_cancel _ _).symm,
    residual_traceless hn K⟩,?_⟩
  rintro ⟨B,W⟩ ⟨e,h⟩
  have w : W = K - outer B := eq_sub_of_add_eq' e.symm
  rw [w,contract_sub,sub_eq_zero] at h
  apply Prod.ext
  · exact h.symm ▸ (schouten_outer hn B).symm
  · change W = K - outer (schouten (contract K))
    rw [h,schouten_outer hn B,w]

namespace Patch
variable (P : Patch n A)

def Schouten := schouten (P.inv * P.Ric)
def Weyl := residual P.Riem

theorem weyl_alternating : Alternating P.Weyl :=
  P.pair_skew.sub (outer_alternating _)

theorem weyl_traceless (hn : 3 ≤ n) : contract P.Weyl = 0 :=
  residual_traceless hn _

theorem weyl_decomposition : P.Riem = outer P.Schouten + P.Weyl := by
  rw [Weyl,residual,Schouten,ricci_contraction,add_sub_cancel]

theorem weyl_and_ricci : P.Riem = 0 ↔ P.Weyl = 0 ∧ P.Ric = 0 := by
  have zo : outer (0 : Mat n A) = 0 := by
    funext a b c d
    simp [outer]
  constructor
  · intro e
    have zc : contract (0 : Four n A) = 0 := by ext; simp [contract]
    have zr : P.Ric = 0 := by rw [P.ricci_recovery,e,zc,Matrix.mul_zero]
    exact ⟨by rw [Weyl,residual,ricci_contraction,zr,e]; simp [schouten,zo],zr⟩
  · rintro ⟨h,r⟩
    rw [P.weyl_decomposition,h,Schouten,r]
    simp [schouten,zo]

end Patch
end
end Theory.EinsteinGeometry
