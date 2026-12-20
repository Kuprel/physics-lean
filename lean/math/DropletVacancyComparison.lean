import math.DropletVacancySignal
import math.DropletCellComparison

/-!
# Exact finite-rank comparison of the vacancy with the matrix

The signed amplitude is fixed by the one-hole action, the vacuum
scale of the occupied orbitals, and the isometric restoration of
translation. This file compares it with the normalized insertion
of the traceless matrix oscillator.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet

variable {N k q : ℕ}

theorem vacancy_weight (h : k ≤ N) :
    Vacancy.weight N k = ((N-k).factorial:ℝ) * retained N k := by
  rw [Vacancy.formula h,retained,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Vacancy.term,term,← Nat.factorial_mul_ascFactorial,Nat.cast_mul]
  ring

theorem vacancy_phase (n : 0 < N) (u : 0 < q) :
    Vacancy.harmonic N q = -(-1:ℂ)^q * (dressing N q:ℂ) := by
  have v : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  have s : ((N:ℂ)+1)*(N:ℂ)⁻¹ = 1+(N:ℂ)⁻¹ := by field_simp
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  rw [Vacancy.harmonic,Vacancy.offset,dressing,Nat.succ_sub_one,
    show -(N:ℂ)⁻¹ + -1 = -(1+(N:ℂ)⁻¹) by ring,
    neg_pow ((N:ℂ)⁻¹),neg_pow (1+(N:ℂ)⁻¹)]
  push_cast
  rw [pow_succ (1+(N:ℂ)⁻¹),pow_succ ((N:ℂ)⁻¹)]
  linear_combination (-1:ℂ)^r.succ * ((N:ℂ)⁻¹)^r * s

theorem vacancy_magnitude (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    dressing N q * Vacancy.magnitude N k q = Real.sqrt (strength N k q) := by
  have a : 0 ≤ dressing N q * Vacancy.magnitude N k q := by
    have := positive_dressing u N
    unfold Vacancy.magnitude
    positivity
  rw [← Real.sqrt_sq a,mul_pow,Vacancy.magnitude_sq h d u,
    vacancy_weight (show k-q ≤ N by omega),vacancy_weight h,cell_weight,
    show N-(k-q) = N-k+q by omega,← Nat.factorial_mul_ascFactorial,
    Nat.cast_mul,strength]
  have w : (↑(N-k).factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem vacancy_exact (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    Vacancy.reading N k q = extremal N k q := by
  rw [Vacancy.reading_eq h d u,vacancy_phase (by omega) (by omega),
    normalized_three_point h d u,← vacancy_magnitude h d u,Complex.ofReal_mul,mul_assoc]

theorem vacancy_universal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Vacancy.Hole N →ₗ[ℂ] H} (i : Vacancy.Isometric P)
    (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    Vacancy.transition P k q = extremal N k q := by
  rw [Vacancy.unique i h d u,vacancy_exact h d u]

theorem vacancy_zero (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    Vacancy.reading N k q = 0 ↔ k-q = 1 := by
  rw [vacancy_exact h d u,extinguished h d u]

end
end Theory.Giant.Sea.FiniteRank
