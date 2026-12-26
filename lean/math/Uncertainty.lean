import Mathlib
import math.Irreducible

/-!
# The uncertainty relation

The section "A smallest meaningful length" of the page starts from one quantum fact: to see
detail of size `Δx` a probe needs a momentum of about `ħ / Δx`. The page calls it the
uncertainty relation between position and momentum and does not prove it.

This file proves the general relation, which is due to Robertson. Take two measurements `A`
and `B` and any state `ψ`. The product of their spreads in that state is at least half the
size of the average of `A B - B A`.

## Setting

* `E` is a space of state vectors with an inner product. It may have infinitely many levels.
* A measurement is a symmetric linear map `A` on `E`, one with `⟪A x, y⟫ = ⟪x, A y⟫`.
* `mean A ψ` is the average of `A` in the state `ψ`.
* `spread A ψ` is the length of `A ψ - (mean A ψ) ψ`. For a state of length one its square is
  the average of `A²` minus the square of the average of `A`. That is `spread_sq`.

## Main results

* `robertson`: `|⟪ψ, (A B - B A) ψ⟫| / 2 ≤ spread A ψ * spread B ψ`.
* `canonical_pair`: if `A B - B A = i ħ`, then `ħ / 2 ≤ spread A ψ * spread B ψ` for every
  state of length one. This is the textbook form.
* `no_canonical_pair_of_matrices`: no two matrices have `A B - B A = i ħ` with `ħ ≠ 0`. So a
  pair like position and momentum needs infinitely many levels.

## What is not here

Position and momentum on wave functions are a pair with `A B - B A = i ħ`. That pair is not
built here. `canonical_pair` says what follows once such a pair is given.
-/

namespace Theory.Uncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The average of the measurement `A` in the state `ψ`. -/
noncomputable def mean (A : E →ₗ[ℂ] E) (ψ : E) : ℝ := (inner ℂ ψ (A ψ)).re

/-- The spread of the measurement `A` in the state `ψ`. -/
noncomputable def spread (A : E →ₗ[ℂ] E) (ψ : E) : ℝ := ‖A ψ - ((mean A ψ : ℝ) : ℂ) • ψ‖

/-- The squared length of a vector is the real part of its inner product with itself. -/
theorem norm_sq_eq (x : E) : ‖x‖ ^ 2 = (inner ℂ x x).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

/-- A state of length one has inner product one with itself. -/
theorem inner_self_of_unit (ψ : E) (hψ : ‖ψ‖ = 1) : inner ℂ ψ ψ = 1 := by
  apply Complex.ext
  · rw [Complex.one_re, ← norm_sq_eq ψ, hψ, one_pow]
  · rw [Complex.one_im]
    exact inner_self_im (𝕜 := ℂ) ψ

/-- The average of a symmetric measurement is a real number. -/
theorem inner_eq_mean (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (ψ : E) :
    inner ℂ ψ (A ψ) = ((mean A ψ : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact hA.im_inner_self_apply ψ

/-- **The spread is the textbook one.** For a state of length one, the square of the spread
is the average of `A²` minus the square of the average of `A`. -/
theorem spread_sq (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (ψ : E) (hψ : ‖ψ‖ = 1) :
    spread A ψ ^ 2 = (inner ℂ ψ (A (A ψ))).re - mean A ψ ^ 2 := by
  have expand : inner ℂ (A ψ - ((mean A ψ : ℝ) : ℂ) • ψ) (A ψ - ((mean A ψ : ℝ) : ℂ) • ψ)
      = inner ℂ ψ (A (A ψ)) - ((mean A ψ : ℝ) : ℂ) * inner ℂ ψ (A ψ)
        - ((mean A ψ : ℝ) : ℂ) * inner ℂ ψ (A ψ)
        + ((mean A ψ : ℝ) : ℂ) * ((mean A ψ : ℝ) : ℂ) * inner ℂ ψ ψ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hA ψ (A ψ), hA ψ ψ]
    ring
  unfold spread
  rw [norm_sq_eq, expand, inner_eq_mean A hA ψ, inner_self_of_unit ψ hψ]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- The inequality behind the uncertainty relation, with any two real numbers `a` and `b` in
place of the averages. -/
theorem commutator_le (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E)
    (a b : ℝ) :
    ‖inner ℂ ψ (A (B ψ) - B (A ψ))‖ ≤ 2 * ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ := by
  have key : inner ℂ ψ (A (B ψ) - B (A ψ))
      = inner ℂ (A ψ - (a : ℂ) • ψ) (B ψ - (b : ℂ) • ψ)
        - inner ℂ (B ψ - (b : ℂ) • ψ) (A ψ - (a : ℂ) • ψ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hA ψ (B ψ), hB ψ (A ψ), hA ψ ψ, hB ψ ψ]
    ring
  rw [key]
  calc ‖inner ℂ (A ψ - (a : ℂ) • ψ) (B ψ - (b : ℂ) • ψ)
          - inner ℂ (B ψ - (b : ℂ) • ψ) (A ψ - (a : ℂ) • ψ)‖
      ≤ ‖inner ℂ (A ψ - (a : ℂ) • ψ) (B ψ - (b : ℂ) • ψ)‖
          + ‖inner ℂ (B ψ - (b : ℂ) • ψ) (A ψ - (a : ℂ) • ψ)‖ := norm_sub_le _ _
    _ ≤ ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖
          + ‖B ψ - (b : ℂ) • ψ‖ * ‖A ψ - (a : ℂ) • ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ := by ring

/-- **The uncertainty relation.** For two measurements `A` and `B` and any state `ψ`, the
product of the spreads is at least half the size of the average of `A B - B A`. Two
measurements can both be sharp in one state only if that average is zero. -/
theorem robertson (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    ‖inner ℂ ψ (A (B ψ) - B (A ψ))‖ / 2 ≤ spread A ψ * spread B ψ := by
  have h := commutator_le A B hA hB ψ (mean A ψ) (mean B ψ)
  unfold spread
  linarith

/-- **The textbook form.** Suppose `A B - B A = i ħ`, as for position and momentum. Then in
every state of length one the product of the two spreads is at least `ħ / 2`. -/
theorem canonical_pair (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hbar : ℝ)
    (h : ∀ ψ : E, A (B ψ) - B (A ψ) = (Complex.I * (hbar : ℂ)) • ψ) (ψ : E) (hψ : ‖ψ‖ = 1) :
    |hbar| / 2 ≤ spread A ψ * spread B ψ := by
  have h1 := robertson A B hA hB ψ
  have h2 : ‖inner ℂ ψ (A (B ψ) - B (A ψ))‖ = |hbar| := by
    rw [h ψ, inner_smul_right, inner_self_of_unit ψ hψ, mul_one, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h2] at h1
  exact h1

/-- **Finitely many levels cannot hold such a pair.** For matrices of any size `N ≥ 1`, the
trace of `A B - B A` is zero and the trace of the identity is `N`. So `A B - B A = c` forces
`c = 0`. -/
theorem no_canonical_pair_of_matrices {N : ℕ} (hN : 0 < N) (A B : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) (h : A * B - B * A = c • (1 : Matrix (Fin N) (Fin N) ℂ)) : c = 0 := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at ht
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases mul_eq_zero.mp ht.symm with h0 | h0
  · exact h0
  · exact absurd h0 hN'

end Theory.Uncertainty
