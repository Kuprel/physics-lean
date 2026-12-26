import math.HusimiMoments
import math.SliceKernel
import math.FermionFactor

/-!
# Pauli exclusion for the one-body Husimi density

For a fixed complex point, lift each evaluation back by a truncated
reproducing kernel. The lifted components are orthogonal since double
evaluation of an alternating polynomial at equal coordinates vanishes.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open FockSlice CompletedFock QuantumField MvPolynomial Equiv
open MatrixOscillator (Alternating)
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} {p : Fock (Fin n)}

theorem coincidence (hp : Alternating p) {i j : Fin n} (h : i ≠ j) (z : ℂ) :
    slice i z (slice j z p) = 0 := by
  have e (f : Fock (Fin n)) :
      slice i z (slice j z (rename (swap i j) f)) = slice i z (slice j z f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g a b => simp only [map_add, a, b]
    | mul_X f k a =>
      simp only [map_mul, rename_X, a]
      by_cases u : k = i
      · subst k; simp [slice_X, h]
      by_cases v : k = j
      · subst k; simp [slice_X, h]
      rw [swap_apply_of_ne_of_ne u v]
  specialize e p
  rw [hp, Perm.sign_swap h] at e
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    map_neg] at e
  exact neg_eq_self.mp e

def kernelNorm (z : ℂ) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), (‖z‖^2)^k / k.factorial

theorem slice_coherent (i : Fin n) (z : ℂ) (d : ℕ) :
    slice i z (coherent i z d) = C (kernelNorm z d : ℂ) := by
  simp only [coherent, kernelNorm, Complex.ofReal_sum, map_sum, map_smul, map_pow, slice_X, ite_true]
  simp only [MvPolynomial.smul_eq_C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow C, ← map_mul]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, mul_pow, Complex.ofReal_natCast]
  ring

def lift (p : Fock (Fin n)) (z : ℂ) : Hilbert (Fin n) :=
  ∑ i, embed (component i z p.totalDegree p)

theorem lift_overlap (p : Fock (Fin n)) (z : ℂ) :
    ⟪lift p z,embed p⟫_ℂ = (evaluation p z : ℂ) := by
  rw [lift, sum_inner, evaluation, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reproduce _ _ _ _ _ (degreeOf_le_totalDegree _ _), inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

theorem lift_pair (hp : Alternating p) (z : ℂ) (i j : Fin n) :
    ⟪embed (component i z p.totalDegree p), embed (component j z p.totalDegree p)⟫_ℂ =
      if j = i then ↑(kernelNorm z p.totalDegree) * (↑(‖embed (slice i z p)‖^2) : ℂ) else 0 := by
  rw [reproduce _ _ _ _ _ (degree_component i j _ _ _ (degreeOf_le_totalDegree _ _)),
    component, map_mul]
  split
  · subst j
    rw [slice_coherent, slice_twice, ← MvPolynomial.smul_eq_C_mul, map_smul,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  · next h => rw [coincidence hp (Ne.symm h), mul_zero, map_zero, inner_zero_right]

theorem lift_norm (hp : Alternating p) (z : ℂ) :
    ‖lift p z‖^2 = kernelNorm z p.totalDegree * evaluation p z := by
  apply Complex.ofReal_injective
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (lift p z)
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at e
  rw [← e]
  simp only [lift, sum_inner, inner_sum, lift_pair hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    evaluation, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]

theorem eval_bound (hp : Alternating p) (z : ℂ) :
    evaluation p z ≤ kernelNorm z p.totalDegree * ‖embed p‖ ^ 2 := by
  have hn : 0 ≤ evaluation p z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := norm_inner_le_norm (𝕜 := ℂ) (lift p z) (embed p)
  rw [lift_overlap, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h
  have g := pow_le_pow_left₀ hn h 2
  rw [mul_pow, lift_norm hp, sq, mul_comm (kernelNorm _ _), mul_assoc] at g
  rcases hn.eq_or_lt with e|e
  · rw [← e]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  · exact le_of_mul_le_mul_left g e

theorem exclusion (hp : Alternating p) (z : ℂ) : density p z ≤ ‖embed p‖^2 := by
  rw [density, PlaneGaussian.gaussian, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    mul_comm (‖embed p‖^2)]
  exact (eval_bound hp z).trans (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (sq_nonneg _) _) (sq_nonneg _))

end
end Theory.Husimi
