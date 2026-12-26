import Mathlib
import math.Irreducible

/-!
# Removing the part of the dynamics away from a local observable

All generators include the factor i in the Heisenberg equation.
Conjugation by the evolution away from a given support preserves the
norm and removes every Hamiltonian term commuting with the observable.
-/
namespace Theory.LocalCommutator
open NormedSpace
noncomputable section
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def comm (A B : E) := A*B - B*A
def rotate (S X : E) (t : ℝ) := exp (t • (-S)) * X * exp (t • S)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem comm_estimate (A X : E) : ‖comm A X‖ ≤ 2*‖A‖*‖X‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le A X) (norm_mul_le X A)).trans ?_)
  linarith

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem reduce {S A : E} (h : Commute S A) (T X : E) :
    -S * comm A X + comm A (comm (S+T) X) + comm A X * S = comm A (comm T X) := by
  unfold comm
  have h' : S*A = A*S := h.eq
  have h₁ : S*A*X = A*S*X := congrArg (· * X) h'
  have h₂ : X*(S*A) = X*(A*S) := congrArg (X * ·) h'
  rw [mul_assoc,mul_assoc] at h₁
  noncomm_ring [h₁,h₂]

theorem rotate_derivative (S : E) {X : ℝ → E} {Y : E} {t : ℝ} (h : HasDerivAt X Y t) :
    HasDerivAt (fun s => rotate S (X s) s) (rotate S (-S * X t + Y + X t * S) t) t := by
  have he := ((hasDerivAt_exp_smul_const (-S) t).fun_mul h).fun_mul (hasDerivAt_exp_smul_const' S t)
  simp only [rotate,mul_assoc,add_mul,mul_add] at he ⊢
  exact he

theorem derivative {H A S : E} {B : ℝ → E} {t : ℝ} (h : Commute S A)
    (hb : HasDerivAt B (comm H (B t)) t) :
    HasDerivAt (fun s => rotate S (comm A (B s)) s)
      (rotate S (comm A (comm (H-S) (B t))) t) t := by
  have hx : HasDerivAt (fun s => comm A (B s)) (comm A (comm H (B t))) t :=
    (hb.const_mul A).sub (hb.mul_const A)
  have e := reduce h (H-S) (B t)
  rw [add_sub_cancel] at e
  rw [← e]
  exact rotate_derivative S hx

variable [StarRing E] [CStarRing E] [StarModule ℝ E]

theorem rotate_norm {S : E} (hs : star S = -S) (X : E) (t : ℝ) : ‖rotate S X t‖ = ‖X‖ := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ E
  have h1 : exp (t • S) ∈ unitary E := exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by simp [hs]))
  have h2 : exp (t • (-S)) ∈ unitary E := exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by simp [hs]))
  rw [rotate,CStarRing.norm_mul_mem_unitary _ h1,CStarRing.norm_mem_unitary_mul _ h2]

omit [CompleteSpace E] [StarRing E] [CStarRing E] [StarModule ℝ E] in
theorem start (S X : E) : rotate S X 0 = X := by simp [rotate]
end
end Theory.LocalCommutator
