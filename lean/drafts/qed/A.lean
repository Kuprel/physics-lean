import Mathlib
import FromAxioms.Soft
import FromAxioms.Spin
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.QED

open Matrix
open FromAxioms.Forces (sgn eta ksq kdot candidate1)
open FromAxioms.Soft (slash dot gam g0 g1 g2 g3)

/-! ## Part 1. Dirac's equation -/

section Clifford

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The product of two spacetime vectors, written out: minus the time parts plus the three
space parts. -/
theorem dot_expand (p q : Fin 4 → ℝ) :
    dot p q = -(p 0 * q 0) + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by
  simp only [dot, Fin.sum_univ_four, Forces.eta_00, Forces.eta_11, Forces.eta_22,
    Forces.eta_33, Forces.eta_01, Forces.eta_02, Forces.eta_03, Forces.eta_10, Forces.eta_12,
    Forces.eta_13, Forces.eta_20, Forces.eta_21, Forces.eta_23, Forces.eta_30, Forces.eta_31,
    Forces.eta_32]
  ring

/-- Contracting with Dirac's matrices respects sums of vectors. -/
theorem slash_add (γ : Fin 4 → R) (p q : Fin 4 → ℝ) :
    slash γ (p + q) = slash γ p + slash γ q := by
  simp only [slash, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Contracting with Dirac's matrices respects differences of vectors. -/
theorem slash_sub (γ : Fin 4 → R) (p q : Fin 4 → ℝ) :
    slash γ (p - q) = slash γ p - slash γ q := by
  simp only [slash, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The unit vector along direction `μ` contracts to the matrix `γ μ`. -/
theorem slash_single (γ : Fin 4 → R) (μ : Fin 4) : slash γ (Pi.single μ 1) = γ μ := by
  simp [slash, Pi.single_apply]

/-- The product of two unit vectors is the entry of the metric. -/
theorem dot_single (μ ν : Fin 4) :
    dot (Pi.single μ 1) (Pi.single ν 1) = eta μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [dot_expand, Forces.eta, Forces.sgn]

/-- If twice `x` equals twice `y` then `x = y`. -/
theorem eq_of_add_self_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {x y : M}
    (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℝ) • x = (2 : ℝ) • y := by rw [two_smul, two_smul, h]
  exact smul_right_injective M (two_ne_zero) h2

/-- **Dirac's equation is forced.** Look for an equation of first order, `(γ·p) u = w u`,
whose square is the relation between energy, momentum and mass. That asks for
`(γ·p)² = p·p` for every `p`. It holds exactly when the four objects `γ` obey Clifford's
rule: two different ones anticommute, and each squares to its sign in the metric. -/
theorem dirac_square_iff_clifford (γ : Fin 4 → R) :
    (∀ p : Fin 4 → ℝ, slash γ p * slash γ p = dot p p • (1 : R)) ↔
      ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : R) := by
  constructor
  · intro H μ ν
    have h1 := H (Pi.single μ 1 + Pi.single ν 1)
    have h2 := H (Pi.single μ 1)
    have h3 := H (Pi.single ν 1)
    rw [slash_add, slash_single, slash_single] at h1
    rw [slash_single] at h2 h3
    have hd : dot (Pi.single μ 1 + Pi.single ν 1) (Pi.single μ 1 + Pi.single ν 1)
        = dot (Pi.single μ 1) (Pi.single μ 1) + dot (Pi.single ν 1) (Pi.single ν 1)
          + 2 * dot (Pi.single μ 1) (Pi.single ν 1) := by
      simp only [dot_expand, Pi.add_apply]
      ring
    have hs : γ μ * γ ν + γ ν * γ μ
        = (γ μ + γ ν) * (γ μ + γ ν) - γ μ * γ μ - γ ν * γ ν := by noncomm_ring
    rw [hs, h1, h2, h3, hd]
    simp only [dot_single]
    module
  · intro hγ p
    have h := Soft.slash_anticomm γ hγ p p
    apply eq_of_add_self_eq
    rw [h, ← add_smul]
    congr 1
    ring

/-- **One component is not enough.** Ordinary numbers, or any quantities that commute with
each other, cannot obey Clifford's rule. So the wave of Dirac's equation must have several
components. -/
theorem no_commuting_dirac_matrices {S : Type*} [CommRing S] [Algebra ℝ S] [Nontrivial S]
    (γ : Fin 4 → S) : ¬ ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : S) := by
  intro h
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  rw [Forces.eta_00] at h00
  rw [Forces.eta_11] at h11
  rw [Forces.eta_01, mul_zero, zero_smul] at h01
  have e0 : γ 0 * γ 0 = -1 := by
    apply eq_of_add_self_eq
    rw [h00]
    module
  have e1 : γ 1 * γ 1 = 1 := by
    apply eq_of_add_self_eq
    rw [h11]
    module
  have e01 : γ 0 * γ 1 = 0 := by
    apply eq_of_add_self_eq
    rw [add_zero, ← h01, mul_comm (γ 1) (γ 0)]
  have key : (γ 0 * γ 1) * (γ 0 * γ 1) = -1 := by
    calc (γ 0 * γ 1) * (γ 0 * γ 1) = (γ 0 * γ 0) * (γ 1 * γ 1) := by ring
      _ = -1 := by rw [e0, e1, mul_one]
  rw [e01, mul_zero] at key
  have : (1 : S) = 0 := by
    have h2 := congrArg Neg.neg key
    rw [neg_zero, neg_neg] at h2
    exact h2.symm
  exact one_ne_zero this

end Clifford

/-! ## Part 2. The mass shell, and two plus two components -/

/-- A real number times a complex matrix is the same as that number, read as complex,
times the matrix. -/
theorem real_smul_matrix {n : Type*} (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := by
  ext i j
  simp

section Shell

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The eigenvalue of Dirac's operator squares to `p·p`.** If a nonzero `u` obeys
`(γ·p) u = c u`, then `c² = p·p`. -/
theorem dirac_eigenvalue_sq (γ : Fin 4 → Matrix n n ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : Matrix n n ℂ))
    (p : Fin 4 → ℝ) (c : ℂ) (u : n → ℂ) (hu : u ≠ 0) (h : slash γ p *ᵥ u = c • u) :
    c ^ 2 = ((dot p p : ℝ) : ℂ) := by
  have h2 : slash γ p *ᵥ (slash γ p *ᵥ u) = (c * c) • u := by
    rw [h, Matrix.mulVec_smul, h, smul_smul]
  rw [Matrix.mulVec_mulVec, (dirac_square_iff_clifford γ).2 hγ p, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have h3 := congrFun h2 i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at h3
  have hi' : u i ≠ 0 := hi
  rw [sq]
  exact (mul_right_cancel₀ hi' h3).symm

/-- **A Dirac particle is on the mass shell.** If a nonzero `u` solves Dirac's equation
with mass `m`, with either sign, then energy, momentum and mass obey
`E² = p² + m²`. This is the relation of the top-speed box, with `c = 1`. -/
theorem dirac_on_shell (γ : Fin 4 → Matrix n n ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : Matrix n n ℂ))
    (p : Fin 4 → ℝ) (m : ℝ) (u : n → ℂ) (hu : u ≠ 0)
    (h : slash γ p *ᵥ u = (Complex.I * m) • u ∨ slash γ p *ᵥ u = (-(Complex.I * m)) • u) :
    p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2 := by
  have hc : ((dot p p : ℝ) : ℂ) = ((-(m ^ 2) : ℝ) : ℂ) := by
    rcases h with h | h
    · rw [← dirac_eigenvalue_sq γ hγ p _ u hu h]
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    · rw [← dirac_eigenvalue_sq γ hγ p _ u hu h]
      push_cast
      rw [neg_sq, mul_pow, Complex.I_sq]
      ring
  have hr : dot p p = -(m ^ 2) := Complex.ofReal_injective hc
  rw [dot_expand] at hr
  linear_combination -hr

end Shell

/-- For a particle at rest only the time matrix is left. -/
theorem slash_rest (m : ℝ) : slash gam ![m, 0, 0, 0] = m • g0 := by
  simp [slash, Fin.sum_univ_four, gam]

/-- **Dirac's equation has solutions.** For a particle at rest with mass `m` there are two
independent solutions with the sign `+` and two with the sign `-`. All four are written
out. -/
theorem rest_solutions (m : ℝ) :
    slash gam ![m, 0, 0, 0] *ᵥ ![1, 0, Complex.I, 0]
        = (Complex.I * m) • ![1, 0, Complex.I, 0] ∧
      slash gam ![m, 0, 0, 0] *ᵥ ![0, 1, 0, Complex.I]
        = (Complex.I * m) • ![0, 1, 0, Complex.I] ∧
      slash gam ![m, 0, 0, 0] *ᵥ ![1, 0, -Complex.I, 0]
        = (-(Complex.I * m)) • ![1, 0, -Complex.I, 0] ∧
      slash gam ![m, 0, 0, 0] *ᵥ ![0, 1, 0, -Complex.I]
        = (-(Complex.I * m)) • ![0, 1, 0, -Complex.I] := by
  have h1 : (m : ℂ) * Complex.I = Complex.I * m := mul_comm _ _
  have h2 : Complex.I * (m : ℂ) * Complex.I = -m := by
    rw [mul_right_comm, Complex.I_mul_I, neg_one_mul]
  rw [slash_rest]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [g0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2]

/-- The first solution at rest is not the zero vector. -/
theorem rest_solution_ne_zero : (![1, 0, Complex.I, 0] : Fin 4 → ℂ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

section Projectors

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Half of `1 + N / c`. When `N² = c²` this picks out the part on which `N` acts as the
number `c`. -/
noncomputable def shellProj (c : ℂ) (N : R) : R := (1 / 2 : ℂ) • (1 + c⁻¹ • N)

/-- Applying the half twice is the same as applying it once. -/
theorem shellProj_idem (c : ℂ) (hc : c ≠ 0) (N : R) (hN : N * N = (c * c) • (1 : R)) :
    shellProj c N * shellProj c N = shellProj c N := by
  unfold shellProj
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hN, smul_add,
    smul_smul]
  match_scalars <;> field_simp <;> ring

/-- The two halves add up to everything. -/
theorem shellProj_add_neg (c : ℂ) (N : R) : shellProj c N + shellProj (-c) N = 1 := by
  unfold shellProj
  rw [inv_neg]
  module

/-- The two halves have nothing in common. -/
theorem shellProj_mul_neg (c : ℂ) (hc : c ≠ 0) (N : R) (hN : N * N = (c * c) • (1 : R)) :
    shellProj c N * shellProj (-c) N = 0 := by
  unfold shellProj
  simp only [inv_neg, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hN,
    smul_add, smul_smul, neg_smul, smul_neg, mul_neg]
  match_scalars <;> field_simp <;> ring

/-- On its half, `N` acts as the number `c`. -/
theorem mul_shellProj (c : ℂ) (hc : c ≠ 0) (N : R) (hN : N * N = (c * c) • (1 : R)) :
    N * shellProj c N = c • shellProj c N := by
  unfold shellProj
  simp only [mul_add, mul_one, mul_smul_comm, hN, smul_add, smul_smul]
  match_scalars <;> field_simp

end Projectors

end FromAxioms.QED
