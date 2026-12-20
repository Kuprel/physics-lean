import math.HusimiBound
import Mathlib.Analysis.Complex.Liouville

/-!
# Polarizing the one-body measurement

Using the exponential of the mixed inner product makes the off-diagonal
bound translation independent. Cauchy's derivative estimate then applies
to every matrix element with one constant for every rank.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open FockSlice CompletedFock QuantumField MatrixOscillator Metric
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} {p q : Fock (Fin n)}

def mixed (p q : Fock (Fin n)) (z w : ℂ) :=
  (∑ i, ⟪embed (slice i z p),embed (slice i w q)⟫_ℂ) * Complex.exp (-⟪z,w⟫_ℂ)

theorem diagonal (p q : Fock (Fin n)) (z : ℂ) : mixed p q z z = symbol p q z := by
  rw [mixed, inner_self_eq_norm_sq_to_K, Finset.sum_mul]
  simp only [symbol, atPoint, PlaneGaussian.gaussian, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow]
  rfl

theorem flip (p q : Fock (Fin n)) (z w : ℂ) : conj (mixed p q z w) = mixed q p w z := by
  simp only [mixed, map_mul, map_sum, inner_conj_symm, ← Complex.exp_conj, map_neg]

theorem mixed_entire (p q : Fock (Fin n)) (z : ℂ) : Differentiable ℂ (mixed p q z) := by
  unfold mixed
  refine Differentiable.mul (Differentiable.fun_sum fun i _ => ?_) ?_
  · induction q using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, inner_add_right]; exact ha.add hb
    | monomial d c =>
      simp only [slice_monomial, map_smul, inner_smul_right]
      fun_prop
  · simp only [RCLike.inner_apply']
    fun_prop

theorem eval_exp (hp : Alternating p) (z : ℂ) :
    evaluation p z ≤ ‖embed p‖^2 * Real.exp (‖z‖^2) := by
  have h := exclusion hp z
  rwa [density, PlaneGaussian.gaussian, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h

theorem mixed_bound (hp : Alternating p) (hq : Alternating q) (z w : ℂ) :
    ‖mixed p q z w‖ ≤ ‖embed p‖ * ‖embed q‖ * Real.exp (‖w-z‖^2 / 2) := by
  let a (i : Fin n) := ‖embed (slice i z p)‖
  let b (i : Fin n) := ‖embed (slice i w q)‖
  have h : ‖∑ i, ⟪embed (slice i z p),embed (slice i w q)⟫_ℂ‖ ≤ ∑ i, a i * b i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _)
  have hh := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans (mul_le_mul (eval_exp hp z) (eval_exp hq w)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mixed, norm_mul, mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  rw [Complex.norm_exp, Complex.neg_re, norm_sub_rev, norm_sub_sq (𝕜 := ℂ),
    RCLike.re_to_complex, mul_pow, mul_pow, sq (Real.exp _), sq (Real.exp _),
    ← Real.exp_add, ← Real.exp_add]
  rw [mul_mul_mul_comm (‖embed p‖^2), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf


theorem diagonal_shift (hp : Alternating p) (hq : Alternating q) {z w : ℂ} (hw : ‖w-z‖ ≤ 1) :
    ‖mixed p q z w - mixed p q z z‖ ≤ ‖embed p‖ * ‖embed q‖ * Real.exp 2 * ‖w-z‖ := by
  have hd := mixed_entire p q z
  apply (convex_closedBall z 1).norm_image_sub_le_of_norm_deriv_le (fun u _ => hd u) _
    (mem_closedBall_self zero_le_one) (mem_closedBall.mpr ((dist_eq_norm w z).le.trans hw))
  intro u hu
  rw [← div_one (‖embed p‖ * _ * _)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
  intro v hv
  have h : ‖v-z‖ ≤ 2 := by
    rw [← dist_eq_norm]
    exact (dist_triangle v u z).trans (by linarith [mem_sphere.mp hv, mem_closedBall.mp hu])
  refine (mixed_bound hp hq z v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.exp_le_exp]
  nlinarith [norm_nonneg (v-z)]

theorem shift (hp : Alternating p) (hq : Alternating q) {z w : ℂ} (hw : ‖w-z‖ ≤ 1) :
    ‖symbol p q w - symbol p q z‖ ≤
      2 * Real.exp 2 * ‖w-z‖ * ‖embed p‖ * ‖embed q‖ := by
  rw [← diagonal, ← diagonal]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mixed p q z w) _).trans ?_
  have a := diagonal_shift hq hp (z := w) (w := z) (by rwa [norm_sub_rev])
  rw [norm_sub_rev z w, ← flip p q z w, ← flip p q w w, ← map_sub, RCLike.norm_conj, norm_sub_rev] at a
  exact (add_le_add a (diagonal_shift hp hq hw)).trans_eq (by ring)

end
end Theory.Husimi
