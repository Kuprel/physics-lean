import FromAxioms.Soft
import FromAxioms.Spin

/-!
# Dirac spinors and changes of frame

We use the signature (-,+,+,+) and the matrices in `Soft`. A first-order symbol
linear in momentum squares to p·p precisely for a Clifford family. On the massive
shell the two signs give complementary two-dimensional eigenspaces. The spin
generators obey all the rotation and boost brackets and give half-angle actions.

This is a result about a specified class of linear symbols and about spinors.
The interacting quantum field theory and quantization are outside the argument.
-/

namespace FromAxioms.QED

open Matrix
open FromAxioms.Forces (eta)
open FromAxioms.Soft (slash dot gam g0 g1 g2 g3)

/-! ## Part 1. Dirac's equation -/

section Clifford

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The product of two spacetime vectors, expanded into a negative time term and three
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

/-! ## Part 3. Spin one half and the changes of frame -/

section SpinGenerators

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The generators of the changes of frame on a Dirac wave: a quarter of the commutator of
two of Dirac's matrices. -/
noncomputable def spinGen (γ : Fin 4 → R) (μ ν : Fin 4) : R :=
  (1 / 4 : ℝ) • (γ μ * γ ν - γ ν * γ μ)

/-- Moving one of Dirac's matrices through a product of two others. -/
theorem gamma_triple (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : R)) (μ ν ρ : Fin 4) :
    γ μ * γ ν * γ ρ - γ ρ * (γ μ * γ ν) = (2 * eta ν ρ) • γ μ - (2 * eta μ ρ) • γ ν := by
  have h : γ μ * γ ν * γ ρ - γ ρ * (γ μ * γ ν)
      = γ μ * (γ ν * γ ρ + γ ρ * γ ν) - (γ μ * γ ρ + γ ρ * γ μ) * γ ν := by noncomm_ring
  rw [h, hγ ν ρ, hγ μ ρ, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-- **Dirac's matrices turn like a vector.** The commutator of a generator with one of the
four matrices is their infinitesimal vector transformation, with the metric as the
coefficients. -/
theorem spinGen_commutator (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : R)) (μ ν ρ : Fin 4) :
    spinGen γ μ ν * γ ρ - γ ρ * spinGen γ μ ν = eta ν ρ • γ μ - eta μ ρ • γ ν := by
  have h1 := gamma_triple γ hγ μ ν ρ
  have h2 := gamma_triple γ hγ ν μ ρ
  have h3 : (γ μ * γ ν - γ ν * γ μ) * γ ρ - γ ρ * (γ μ * γ ν - γ ν * γ μ)
      = (γ μ * γ ν * γ ρ - γ ρ * (γ μ * γ ν)) - (γ ν * γ μ * γ ρ - γ ρ * (γ ν * γ μ)) := by
    noncomm_ring
  unfold spinGen
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h3, h1, h2]
  module

end SpinGenerators

/-- **Spin one half carries the changes of frame.** Take four objects that obey Clifford's
rule. Then half their products, with a factor `i`, obey all fifteen commutation rules of
rotations and boosts. -/
theorem lorentz_algebra_of_clifford {R : Type*} [Ring R] [Algebra ℂ R] (a0 a1 a2 a3 : R)
    (h00 : a0 * a0 = -1) (h11 : a1 * a1 = 1) (h22 : a2 * a2 = 1) (h33 : a3 * a3 = 1)
    (h01 : a0 * a1 + a1 * a0 = 0) (h02 : a0 * a2 + a2 * a0 = 0)
    (h03 : a0 * a3 + a3 * a0 = 0) (h12 : a1 * a2 + a2 * a1 = 0)
    (h13 : a1 * a3 + a3 * a1 = 0) (h23 : a2 * a3 + a3 * a2 = 0) :
    Spin.IsLorentzAlgebra (-(Complex.I / 2) • (a2 * a3)) (-(Complex.I / 2) • (a3 * a1))
      (-(Complex.I / 2) • (a1 * a2)) ((Complex.I / 2) • (a0 * a1))
      ((Complex.I / 2) • (a0 * a2)) ((Complex.I / 2) • (a0 * a3)) := by
  have e10 : a1 * a0 = -(a0 * a1) := eq_neg_of_add_eq_zero_right h01
  have e20 : a2 * a0 = -(a0 * a2) := eq_neg_of_add_eq_zero_right h02
  have e30 : a3 * a0 = -(a0 * a3) := eq_neg_of_add_eq_zero_right h03
  have e21 : a2 * a1 = -(a1 * a2) := eq_neg_of_add_eq_zero_right h12
  have e31 : a3 * a1 = -(a1 * a3) := eq_neg_of_add_eq_zero_right h13
  have e32 : a3 * a2 = -(a2 * a3) := eq_neg_of_add_eq_zero_right h23
  have r10 : ∀ x : R, a1 * (a0 * x) = -(a0 * (a1 * x)) := fun x => by
    rw [← mul_assoc, e10, neg_mul, mul_assoc]
  have r20 : ∀ x : R, a2 * (a0 * x) = -(a0 * (a2 * x)) := fun x => by
    rw [← mul_assoc, e20, neg_mul, mul_assoc]
  have r30 : ∀ x : R, a3 * (a0 * x) = -(a0 * (a3 * x)) := fun x => by
    rw [← mul_assoc, e30, neg_mul, mul_assoc]
  have r21 : ∀ x : R, a2 * (a1 * x) = -(a1 * (a2 * x)) := fun x => by
    rw [← mul_assoc, e21, neg_mul, mul_assoc]
  have r31 : ∀ x : R, a3 * (a1 * x) = -(a1 * (a3 * x)) := fun x => by
    rw [← mul_assoc, e31, neg_mul, mul_assoc]
  have r32 : ∀ x : R, a3 * (a2 * x) = -(a2 * (a3 * x)) := fun x => by
    rw [← mul_assoc, e32, neg_mul, mul_assoc]
  have s0 : ∀ x : R, a0 * (a0 * x) = -x := fun x => by
    rw [← mul_assoc, h00, neg_one_mul]
  have s1 : ∀ x : R, a1 * (a1 * x) = x := fun x => by rw [← mul_assoc, h11, one_mul]
  have s2 : ∀ x : R, a2 * (a2 * x) = x := fun x => by rw [← mul_assoc, h22, one_mul]
  constructor <;>
  · simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, e10, e20, e21, e31, e32, r10,
      r20, r30, r21, r31, r32, h22, h33, s0, s1, s2, mul_neg, neg_mul, neg_neg,
      mul_one, smul_neg, neg_smul, smul_smul]
    module

/-! ## Dimensions of the two spaces of solutions -/

section Eigenspaces

open Module

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector for a nonzero eigenvalue has exactly the right range. -/
theorem shell_projection (c : ℂ) (hc : c ≠ 0) (N : Matrix n n ℂ)
    (hN : N * N = (c * c) • (1 : Matrix n n ℂ)) :
    LinearMap.IsProj (Module.End.eigenspace N.toLin' c) (shellProj c N).toLin' := by
  constructor
  · intro x
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, mul_shellProj c hc N hN, Matrix.smul_mulVec]
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx
    rw [Matrix.toLin'_apply, shellProj, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, hx, inv_smul_smul₀ hc]
    module

/-- A traceless square root of a nonzero scalar splits the spinor space in half. -/
theorem shell_dimension (c : ℂ) (hc : c ≠ 0) (N : Matrix n n ℂ)
    (hN : N * N = (c * c) • (1 : Matrix n n ℂ)) (htr : N.trace = 0) :
    2 * finrank ℂ (Module.End.eigenspace N.toLin' c) = Fintype.card n := by
  have h := (shell_projection c hc N hN).trace
  rw [Matrix.trace_toLin'_eq, shellProj, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_one, Matrix.trace_smul, htr, smul_zero, add_zero, smul_eq_mul] at h
  apply Nat.cast_injective (R := ℂ)
  push_cast
  rw [← h]
  ring

/-- The trace of every momentum slash vanishes in the explicit representation. -/
theorem slash_trace (p : Fin 4 → ℝ) : (slash gam p).trace = 0 := by
  simp [slash, gam, Matrix.trace, Fin.sum_univ_four, g0, g1, g2, g3]

theorem massive_square (p : Fin 4 → ℝ) (m : ℝ)
    (hp : p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2) :
    slash gam p * slash gam p =
      (Complex.I * (m : ℂ) * (Complex.I * (m : ℂ))) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [(dirac_square_iff_clifford gam).2 Soft.gam_clifford p, real_smul_matrix]
  have hd : dot p p = -(m ^ 2) := by rw [dot_expand]; linear_combination -hp
  rw [hd, ← sq, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  rfl

/-- **Two plus two.** At every massive on-shell momentum, the two signs yield two
complex dimensions each, including away from the rest frame. -/
theorem dirac_two_plus_two (p : Fin 4 → ℝ) (m : ℝ) (hm : m ≠ 0)
    (hp : p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2) :
    finrank ℂ (Module.End.eigenspace (slash gam p).toLin' (Complex.I * m)) = 2 ∧
      finrank ℂ (Module.End.eigenspace (slash gam p).toLin' (-(Complex.I * m))) = 2 := by
  have hc : Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  have hN := massive_square p m hp
  have h₁ := shell_dimension _ hc _ hN (slash_trace p)
  have h₂ := shell_dimension _ (neg_ne_zero.mpr hc) (slash gam p)
    (by rw [neg_mul_neg]; exact hN) (slash_trace p)
  rw [Fintype.card_fin] at h₁ h₂
  omega


/-- A matrix that anticommutes with an involution is traceless. -/
theorem trace_anti (N B : Matrix n n ℂ) (hs : B * B = 1) (ha : N * B = -(B * N)) :
    N.trace = 0 := by
  have h : N.trace = -N.trace := by
    calc N.trace = (N * B * B).trace := by rw [mul_assoc, hs, mul_one]
      _ = (B * (N * B)).trace := Matrix.trace_mul_comm _ _
      _ = -N.trace := by rw [ha, mul_neg, ← mul_assoc, hs, one_mul, Matrix.trace_neg]
  exact eq_of_add_self_eq (by rw [add_zero, add_eq_zero_iff_eq_neg]; exact h)

/-- Two commuting square roots of -1, both traceless and with traceless product,
give a joint projection with trace one quarter of the dimension. -/
theorem four_dvd_of_joint_projection (X Y : Matrix n n ℂ)
    (hx : X * X = -1) (hy : Y * Y = -1) (hxy : Commute X Y)
    (htx : X.trace = 0) (hty : Y.trace = 0) (htxy : (X * Y).trace = 0) :
    4 ∣ Fintype.card n := by
  let P := shellProj Complex.I X
  let Q := shellProj Complex.I Y
  have hp : P * P = P := shellProj_idem _ Complex.I_ne_zero X
    (by rw [Complex.I_mul_I, neg_one_smul, hx])
  have hq : Q * Q = Q := shellProj_idem _ Complex.I_ne_zero Y
    (by rw [Complex.I_mul_I, neg_one_smul, hy])
  have hpq : Commute P Q :=
    ((Commute.one_left _).add_left (((Commute.one_right _).add_right
      (hxy.smul_left _ |>.smul_right _)).smul_right _)).smul_left _
  have hproj : IsIdempotentElem (P * Q) := by
    show P * Q * (P * Q) = P * Q
    rw [hpq.symm.mul_mul_mul_comm, hp, hq]
  have hl : IsIdempotentElem (P * Q).toLin' := hproj.map Matrix.toLinAlgEquiv'
  refine ⟨finrank ℂ (LinearMap.range (P * Q).toLin'), ?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, ← (LinearMap.IsIdempotentElem.isProj_range _ hl).trace,
    Matrix.trace_toLin'_eq]
  simp only [P, Q, shellProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul,
    mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htx, hty, htxy,
    smul_eq_mul]
  push_cast
  ring

/-- **Four is minimal.** In any finite complex Clifford representation the dimension
is a multiple of four. The commuting observables come from γ⁰ and γ¹γ². -/
theorem clifford_dimension (γ : Fin 4 → Matrix n n ℂ)
    (h : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : Matrix n n ℂ)) :
    4 ∣ Fintype.card n := by
  have sq : ∀ i, γ i * γ i = eta i i • (1 : Matrix n n ℂ) := by
    intro i
    apply eq_of_add_self_eq
    rw [h, mul_smul, two_smul]
  have anti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i) := by
    intro i j hij
    apply eq_neg_of_add_eq_zero_left
    rw [h, Forces.eta_of_ne hij, mul_zero, zero_smul]
  have h0 := sq 0
  have h1 := sq 1
  have h2 := sq 2
  have h3 := sq 3
  rw [Forces.eta_00, neg_one_smul] at h0
  rw [Forces.eta_11, one_smul] at h1
  rw [Forces.eta_22, one_smul] at h2
  rw [Forces.eta_33, one_smul] at h3
  have hc : ∀ i, i ≠ 1 → i ≠ 2 → Commute (γ i) (γ 1 * γ 2) := by
    intro i hi hj
    show γ i * (γ 1 * γ 2) = γ 1 * γ 2 * γ i
    rw [← mul_assoc, anti i 1 hi, neg_mul, mul_assoc, anti i 2 hj, mul_neg, neg_neg,
      mul_assoc]
  refine four_dvd_of_joint_projection (γ 0) (γ 1 * γ 2) h0 ?_
    (hc 0 (by decide) (by decide)) (trace_anti _ _ h1 (anti 0 1 (by decide))) ?_ ?_
  · rw [mul_assoc, ← mul_assoc (γ 2) (γ 1), anti 2 1 (by decide), neg_mul, mul_assoc,
      h2, mul_one, mul_neg, h1]
  · apply trace_anti _ _ h1
    rw [mul_assoc, anti 2 1 (by decide), mul_neg]
  · apply trace_anti _ _ h3
    rw [mul_assoc, ← (hc 3 (by decide) (by decide)).eq, ← mul_assoc, anti 0 3 (by decide),
      neg_mul, mul_assoc]

/-- A nonempty spinor must have at least four components. -/
theorem clifford_minimum [Nonempty n] (γ : Fin 4 → Matrix n n ℂ)
    (h : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : Matrix n n ℂ)) :
    4 ≤ Fintype.card n :=
  Nat.le_of_dvd Fintype.card_pos (clifford_dimension γ h)

end Eigenspaces

/-! ## Finite changes of frame -/

/-- Replace two components of a vector by a 2 by 2 block with diagonal entries C,
upper right entry S and lower left entry T. -/
def mix (μ ν : Fin 4) (C S T : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  p + Pi.single μ ((C - 1) * p μ + S * p ν) + Pi.single ν (T * p μ + (C - 1) * p ν)

theorem mix_entries {μ ν : Fin 4} (h : μ ≠ ν) (C S T : ℝ) (p : Fin 4 → ℝ) :
    mix μ ν C S T p μ = C * p μ + S * p ν ∧
    mix μ ν C S T p ν = T * p μ + C * p ν ∧
    ∀ i, i ≠ μ → i ≠ ν → mix μ ν C S T p i = p i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mix, h]
    ring
  · simp [mix, h.symm]
    ring
  · intro i hi hj
    simp [mix, hi, hj]

section Finite

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- In the plane μν a spin transformation is a scalar plus a multiple of γμ γν. -/
noncomputable def rotor (γ : Fin 4 → R) (μ ν : Fin 4) (x y : ℝ) : R :=
  x • (1 : R) + y • (γ μ * γ ν)

/-- Rotate the μν plane by an angle t, using the half angle on spinors. -/
noncomputable def turn (γ : Fin 4 → R) (μ ν : Fin 4) (t : ℝ) : R :=
  rotor γ μ ν (Real.cos (t / 2)) (-Real.sin (t / 2))

/-- Boost in direction ν with rapidity t. -/
noncomputable def boost (γ : Fin 4 → R) (ν : Fin 4) (t : ℝ) : R :=
  rotor γ 0 ν (Real.cosh (t / 2)) (Real.sinh (t / 2))

/-- The turn by 2π is -1. This holds for any γ, because `turn` puts the half angle in by
definition. That the half angle is forced by Dirac's matrices is `turn_forced`, and the sign
change for any family of spin matrices that follows a rotation is `full_turn_forced`. -/
theorem full_turn (γ : Fin 4 → R) (μ ν : Fin 4) : turn γ μ ν (2 * Real.pi) = -1 := by
  simp [turn, rotor]

theorem two_turns (γ : Fin 4 → R) (μ ν : Fin 4) : turn γ μ ν (4 * Real.pi) = 1 := by
  rw [turn, show 4 * Real.pi / 2 = 2 * Real.pi by ring]
  simp [rotor]

variable (γ : Fin 4 → R)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * eta μ ν) • (1 : R))

include hγ

theorem gamma_square (μ : Fin 4) : γ μ * γ μ = eta μ μ • (1 : R) := by
  apply eq_of_add_self_eq
  rw [hγ, mul_smul, two_smul]

theorem gamma_anti {μ ν : Fin 4} (hne : μ ≠ ν) : γ μ * γ ν = -(γ ν * γ μ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [hγ, Forces.eta_of_ne hne, mul_zero, zero_smul]

theorem plane_square {μ ν : Fin 4} (hne : μ ≠ ν) (hν : eta ν ν = 1) :
    γ μ * γ ν * (γ μ * γ ν) = -(eta μ μ • (1 : R)) := by
  rw [mul_assoc, ← mul_assoc (γ ν) (γ μ), gamma_anti γ hγ hne.symm, neg_mul, mul_assoc,
    gamma_square γ hγ ν, hν, one_smul, mul_one, mul_neg, gamma_square γ hγ μ]

/-- The multiplication law gives circular functions in a spatial plane and hyperbolic
functions in a time-space plane. -/
theorem rotor_mul {μ ν : Fin 4} (hne : μ ≠ ν) (hν : eta ν ν = 1) (x y u v : ℝ) :
    rotor γ μ ν x y * rotor γ μ ν u v =
      rotor γ μ ν (x * u - eta μ μ * y * v) (x * v + y * u) := by
  simp only [rotor, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    plane_square γ hγ hne hν]
  module

theorem rotor_inverse {μ ν : Fin 4} (hne : μ ≠ ν) (hν : eta ν ν = 1) (x y : ℝ)
    (h : x ^ 2 + eta μ μ * y ^ 2 = 1) :
    rotor γ μ ν x y * rotor γ μ ν x (-y) = 1 := by
  rw [rotor_mul γ hγ hne hν, show x * x - eta μ μ * y * -y = 1 by linear_combination h,
    show x * -y + y * x = 0 by ring]
  simp [rotor]

theorem plane_commutator (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    γ μ * γ ν * slash γ p - slash γ p * (γ μ * γ ν) =
      (2 * eta ν ν * p ν) • γ μ - (2 * eta μ μ * p μ) • γ ν := by
  simp only [slash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub, gamma_triple γ hγ]
  simp only [smul_sub, smul_smul]
  simp [eta, mul_ite, ite_smul, Finset.sum_sub_distrib]
  module

/-- Conjugating the momentum operator acts by a two-coordinate change on momentum. -/
theorem rotor_conjugation {μ ν : Fin 4} (hne : μ ≠ ν) (hν : eta ν ν = 1) (x y : ℝ)
    (h : x ^ 2 + eta μ μ * y ^ 2 = 1) (p : Fin 4 → ℝ) :
    rotor γ μ ν x y * slash γ p * rotor γ μ ν x (-y) =
      slash γ (mix μ ν (1 - 2 * eta μ μ * y ^ 2) (2 * x * y) (-2 * eta μ μ * x * y) p) := by
  have hcomm : rotor γ μ ν x y * slash γ p =
      slash γ p * rotor γ μ ν x y +
        y • ((2 * p ν) • γ μ - (2 * eta μ μ * p μ) • γ ν) := by
    have h₀ := plane_commutator γ hγ μ ν p
    rw [hν, mul_one] at h₀
    rw [← h₀]
    simp only [rotor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have h₁ : γ μ * (γ μ * γ ν) = eta μ μ • γ ν := by
    rw [← mul_assoc, gamma_square γ hγ μ, smul_mul_assoc, one_mul]
  have h₂ : γ ν * (γ μ * γ ν) = -γ μ := by
    rw [← mul_assoc, gamma_anti γ hγ hne.symm, neg_mul, mul_assoc,
      gamma_square γ hγ ν, hν, one_smul, mul_one]
  have hs : ∀ i r, slash γ (Pi.single i r) = r • γ i := by
    intro i r
    simp [slash, Pi.single_apply]
  rw [hcomm, add_mul, mul_assoc (slash γ p), rotor_inverse γ hγ hne hν x y h, mul_one,
    mix, slash_add, slash_add, hs, hs]
  simp only [rotor, smul_mul_assoc, sub_mul, mul_add, mul_smul_comm, mul_one, h₁, h₂]
  module


theorem rotor_intertwines {μ ν : Fin 4} (hne : μ ≠ ν) (hν : eta ν ν = 1) (x y : ℝ)
    (h : x ^ 2 + eta μ μ * y ^ 2 = 1) (p : Fin 4 → ℝ) :
    rotor γ μ ν x y * slash γ p =
      slash γ (mix μ ν (1 - 2 * eta μ μ * y ^ 2) (2 * x * y) (-2 * eta μ μ * x * y) p) *
        rotor γ μ ν x y := by
  have hi := rotor_inverse γ hγ hne hν x (-y) (by rw [neg_sq]; exact h)
  rw [neg_neg] at hi
  rw [← rotor_conjugation γ hγ hne hν x y h p, mul_assoc _ (rotor γ μ ν x (-y)), hi, mul_one]

theorem turn_add {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : eta μ μ = 1) (hν : eta ν ν = 1)
    (s t : ℝ) : turn γ μ ν s * turn γ μ ν t = turn γ μ ν (s + t) := by
  rw [turn, turn, turn, rotor_mul γ hγ hne hν, hμ, add_div, Real.cos_add, Real.sin_add]
  congr 1 <;> ring

theorem boost_add {ν : Fin 4} (hne : (0 : Fin 4) ≠ ν) (hν : eta ν ν = 1) (s t : ℝ) :
    boost γ ν s * boost γ ν t = boost γ ν (s + t) := by
  rw [boost, boost, boost, rotor_mul γ hγ hne hν, Forces.eta_00, add_div, Real.cosh_add,
    Real.sinh_add]
  congr 1 <;> ring

/-- Rotation through the full angle t on momentum corresponds to a half-angle on spinors. -/
theorem turn_intertwines {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : eta μ μ = 1)
    (hν : eta ν ν = 1) (t : ℝ) (p : Fin 4 → ℝ) :
    turn γ μ ν t * slash γ p =
      slash γ (mix μ ν (Real.cos t) (-Real.sin t) (Real.sin t) p) * turn γ μ ν t := by
  have h₀ : Real.cos (t / 2) ^ 2 + eta μ μ * (-Real.sin (t / 2)) ^ 2 = 1 := by
    rw [hμ, one_mul, neg_sq, add_comm, Real.sin_sq_add_cos_sq]
  have hc := Real.cos_two_mul' (t / 2)
  have hs := Real.sin_two_mul (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at hc hs
  rw [turn, rotor_intertwines γ hγ hne hν _ _ h₀, hμ, hc, hs]
  congr 3 <;> nlinarith [Real.sin_sq_add_cos_sq (t / 2)]

/-- A finite boost in any spatial coordinate direction. -/
theorem boost_intertwines {ν : Fin 4} (hne : (0 : Fin 4) ≠ ν) (hν : eta ν ν = 1)
    (t : ℝ) (p : Fin 4 → ℝ) :
    boost γ ν t * slash γ p =
      slash γ (mix 0 ν (Real.cosh t) (Real.sinh t) (Real.sinh t) p) * boost γ ν t := by
  have h₀ : Real.cosh (t / 2) ^ 2 + eta 0 0 * Real.sinh (t / 2) ^ 2 = 1 := by
    rw [Forces.eta_00, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sq_sub_sinh_sq]
  have hc := Real.cosh_two_mul (t / 2)
  have hs := Real.sinh_two_mul (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at hc hs
  rw [boost, rotor_intertwines γ hγ hne hν _ _ h₀, Forces.eta_00, hc, hs]
  congr 3 <;> nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)]

end Finite

/-- The transformed wave is a solution at the transformed momentum with the same
eigenvalue, for example under any of the rotations or boosts above. -/
theorem dirac_covariant {n : Type*} [Fintype n] [DecidableEq n]
    (γ : Fin 4 → Matrix n n ℂ) (U : Matrix n n ℂ) (p q : Fin 4 → ℝ) (c : ℂ) (u : n → ℂ)
    (hU : U * slash γ p = slash γ q * U) (hu : slash γ p *ᵥ u = c • u) :
    slash γ q *ᵥ (U *ᵥ u) = c • (U *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, ← hU, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]

/-! ## The electron spin matrices -/

abbrev DiracMat := Matrix (Fin 4) (Fin 4) ℂ

/-- The rotation generator in a spatial plane, in units ℏ = 1. -/
noncomputable def spin (μ ν : Fin 4) : DiracMat :=
  (-(Complex.I / 2)) • (gam μ * gam ν)

/-- The boost generator in the time-ν plane. -/
noncomputable def boostGen (ν : Fin 4) : DiracMat :=
  (Complex.I / 2) • (gam 0 * gam ν)

/-- All fifteen commutation relations hold for the concrete four-component spinor. -/
theorem dirac_lorentz :
    Spin.IsLorentzAlgebra (spin 2 3) (spin 3 1) (spin 1 2)
      (boostGen 1) (boostGen 2) (boostGen 3) :=
  lorentz_algebra_of_clifford g0 g1 g2 g3 Soft.g00 Soft.g11 Soft.g22 Soft.g33
    Soft.g01 Soft.g02 Soft.g03 Soft.g12 Soft.g13 Soft.g23

open scoped Matrix.Norms.Operator in
/-- The infinitesimal generator of the finite rotation is -i times spin. -/
theorem turn_deriv (μ ν : Fin 4) :
    HasDerivAt (turn gam μ ν) (-Complex.I • spin μ ν) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).div_const 2
  refine ((hd.cos.smul_const (1 : DiracMat)).fun_add
    (hd.sin.neg.smul_const (gam μ * gam ν))).congr_deriv ?_
  simp only [zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul,
    zero_smul, zero_add, real_smul_matrix, spin, smul_smul]
  push_cast
  congr 1
  linear_combination -Complex.I_sq / 2

open scoped Matrix.Norms.Operator in
/-- The infinitesimal generator of the boost is -i times the boost matrix. -/
theorem boost_deriv (ν : Fin 4) :
    HasDerivAt (boost gam ν) (-Complex.I • boostGen ν) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).div_const 2
  refine ((hd.cosh.smul_const (1 : DiracMat)).fun_add
    (hd.sinh.smul_const (gam 0 * gam ν))).congr_deriv ?_
  simp only [zero_div, Real.sinh_zero, Real.cosh_zero, zero_mul, one_mul, zero_smul,
    zero_add, real_smul_matrix, boostGen, smul_smul]
  push_cast
  congr 1
  linear_combination Complex.I_sq / 2

theorem spin_sq {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : eta μ μ = 1) (hν : eta ν ν = 1) :
    spin μ ν * spin μ ν = (1 / 4 : ℂ) • (1 : DiracMat) := by
  rw [spin, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    plane_square gam Soft.gam_clifford hne hν, hμ, one_smul, smul_neg, ← neg_smul]
  congr 1
  linear_combination -Complex.I_sq / 4

/-- **Spin one half.** The three squared rotation generators add up to s(s+1) with
s = 1/2, on all four components of the Dirac spinor. -/
theorem dirac_spin_half :
    spin 2 3 * spin 2 3 + spin 3 1 * spin 3 1 + spin 1 2 * spin 1 2 =
      (3 / 4 : ℂ) • (1 : DiracMat) := by
  rw [spin_sq (by decide) Forces.eta_22 Forces.eta_33,
    spin_sq (by decide) Forces.eta_33 Forces.eta_11,
    spin_sq (by decide) Forces.eta_11 Forces.eta_22]
  module

/-- **Exact dispersion relation.** A nonzero solution exists precisely on the mass
shell. The massless case uses the square-zero operator directly, with no division by m. -/
theorem dirac_solution_iff (p : Fin 4 → ℝ) (m : ℝ) :
    (∃ u : Fin 4 → ℂ, u ≠ 0 ∧ slash gam p *ᵥ u = (Complex.I * m) • u) ↔
      p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2 := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact dirac_on_shell gam Soft.gam_clifford p m u hu (Or.inl h)
  · intro hp
    by_cases hm : m = 0
    · subst m
      have hN : slash gam p * slash gam p = 0 := by
        rw [massive_square p 0 hp]
        simp
      let u : Fin 4 → ℂ := ![1, 0, Complex.I, 0]
      by_cases hu : slash gam p *ᵥ u = 0
      · exact ⟨u, rest_solution_ne_zero, by simp [hu]⟩
      · exact ⟨_, hu, by simp [Matrix.mulVec_mulVec, hN]⟩
    · have hdim := (dirac_two_plus_two p m hm hp).1
      have hnon : Nontrivial (Module.End.eigenspace (slash gam p).toLin' (Complex.I * m)) :=
        Module.finrank_pos_iff.mp (by rw [hdim]; norm_num)
      obtain ⟨u, hu⟩ := exists_ne (0 : Module.End.eigenspace (slash gam p).toLin' (Complex.I * m))
      exact ⟨u.val, fun h => hu (Subtype.ext h), Module.End.mem_eigenspace_iff.mp u.property⟩

/-! ## The half angle is forced by the Clifford rule -/

section HalfAngle

open Complex (I)

/-- Evaluate the entries of Dirac's matrices and clear the square of `i`. -/
local macro "schur_norm" : tactic =>
  `(tactic| (simp [Fin.sum_univ_four, gam, g0, g1, g2, g3] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring_nf))

/-- **Only multiples of the identity commute with all four of Dirac's matrices.** The
coefficients below solve the sixty-four linear equations on the sixteen entries. -/
theorem commute_gam_scalar (M : DiracMat) (h : ∀ μ, M * gam μ = gam μ * M) :
    M = M 0 0 • (1 : DiracMat) := by
  have e : ∀ μ i j, ∑ k, M i k * gam μ k j = ∑ k, gam μ i k * M k j := fun μ i j => by
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, h μ]
  have h01 : M 0 1 = 0 := by
    linear_combination (norm := schur_norm)
      ((1/2)) * e 1 0 2 + ((-1/2) * I) * e 2 0 2
  have h02 : M 0 2 = 0 := by
    linear_combination (norm := schur_norm)
      ((-1/2)) * e 0 0 0 + ((1/2)) * e 3 0 0
  have h03 : M 0 3 = 0 := by
    linear_combination (norm := schur_norm)
      ((1/2)) * e 1 0 0 + ((-1/2) * I) * e 2 0 0
  have h10 : M 1 0 = 0 := by
    linear_combination (norm := schur_norm)
      (1) * e 0 1 2 + ((-1/2)) * e 1 0 2 + ((-1/2) * I) * e 2 0 2
  have h11 : M 1 1 = M 0 0 := by
    linear_combination (norm := schur_norm)
      (1) * e 0 1 3 + (-1) * e 1 0 3
  have h12 : M 1 2 = 0 := by
    linear_combination (norm := schur_norm)
      (-1) * e 0 1 0 + ((1/2)) * e 1 0 0 + ((1/2) * I) * e 2 0 0
  have h13 : M 1 3 = 0 := by
    linear_combination (norm := schur_norm)
      ((1/2)) * e 0 0 0 + (-1) * e 0 1 1 + (1) * e 1 0 1 + ((-1/2)) * e 3 0 0
  have h20 : M 2 0 = 0 := by
    linear_combination (norm := schur_norm)
      ((-1/2)) * e 0 0 0 + ((-1/2)) * e 3 0 0
  have h21 : M 2 1 = 0 := by
    linear_combination (norm := schur_norm)
      (-1) * e 0 0 1 + ((-1/2)) * e 1 0 0 + ((1/2) * I) * e 2 0 0
  have h22 : M 2 2 = M 0 0 := by
    linear_combination (norm := schur_norm)
      (-1) * e 0 0 2
  have h23 : M 2 3 = 0 := by
    linear_combination (norm := schur_norm)
      (-1) * e 0 0 3 + ((1/2)) * e 1 0 2 + ((-1/2) * I) * e 2 0 2
  have h30 : M 3 0 = 0 := by
    linear_combination (norm := schur_norm)
      ((-1/2)) * e 1 0 0 + ((-1/2) * I) * e 2 0 0
  have h31 : M 3 1 = 0 := by
    linear_combination (norm := schur_norm)
      ((-1/2)) * e 0 0 0 + (-1) * e 1 0 1 + ((1/2)) * e 3 0 0
  have h32 : M 3 2 = 0 := by
    linear_combination (norm := schur_norm)
      ((-1/2)) * e 1 0 2 + ((-1/2) * I) * e 2 0 2
  have h33 : M 3 3 = M 0 0 := by
    linear_combination (norm := schur_norm)
      (-1) * e 1 0 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- A continuous complex function that starts at one and whose fourth power is always one
is constantly one. Its real part would otherwise pass through one half, which no fourth root
of one has. -/
theorem eq_one_of_pow_four {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 1)
    (h4 : ∀ t, f t ^ 4 = 1) (t : ℝ) : f t = 1 := by
  have hroots : ∀ z : ℂ, z ^ 4 = 1 → z = 1 ∨ z.re ≤ 0 := by
    intro z hz
    have hp : (z - 1) * ((z + 1) * ((z - I) * (z + I))) = 0 := by
      linear_combination hz + (1 - z ^ 2) * Complex.I_sq
    rcases mul_eq_zero.mp hp with h | hp
    · exact Or.inl (sub_eq_zero.mp h)
    right
    rcases mul_eq_zero.mp hp with h | hp
    · rw [eq_neg_of_add_eq_zero_left h]
      norm_num
    rcases mul_eq_zero.mp hp with h | h
    · rw [sub_eq_zero.mp h, Complex.I_re]
    · rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re, Complex.I_re, neg_zero]
  by_contra hne
  have hre : (f t).re ≤ 0 := (hroots _ (h4 t)).resolve_left hne
  have hc : Continuous fun s => (f s).re := Complex.continuous_re.comp hf
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc (f 0).re (f t).re := by
    rw [h0, Complex.one_re, Set.mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn hmem
  rcases hroots _ (h4 s) with h | h
  · simp only [h, Complex.one_re] at hs
    norm_num at hs
  · simp only at hs
    linarith

/-- The turn by the angle t is continuous in t. -/
theorem turn_continuous (μ ν : Fin 4) : Continuous (turn gam μ ν) := by
  unfold turn rotor
  fun_prop

/-- The turn by the angle zero is the identity. -/
theorem turn_zero (μ ν : Fin 4) : turn gam μ ν 0 = 1 := by
  simp [turn, rotor]

variable {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : eta μ μ = 1) (hν : eta ν ν = 1)
include hne hμ hν

/-- Turning back undoes the turn. -/
theorem turn_neg_mul (t : ℝ) : turn gam μ ν (-t) * turn gam μ ν t = 1 := by
  rw [turn_add gam Soft.gam_clifford hne hμ hν, neg_add_cancel, turn_zero]

theorem turn_mul_neg (t : ℝ) : turn gam μ ν t * turn gam μ ν (-t) = 1 := by
  rw [turn_add gam Soft.gam_clifford hne hμ hν, add_neg_cancel, turn_zero]

omit hν in
/-- Conjugating by γμ reverses the turn. -/
theorem gam_turn_gam (t : ℝ) : gam μ * turn gam μ ν t * gam μ = turn gam μ ν (-t) := by
  have hsq := gamma_square gam Soft.gam_clifford μ
  have hanti := gamma_anti gam Soft.gam_clifford hne.symm
  rw [hμ, one_smul] at hsq
  have h : gam μ * (gam μ * gam ν) * gam μ = -(gam μ * gam ν) := by
    rw [← mul_assoc, hsq, one_mul, hanti]
  simp only [turn, rotor, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hsq, h,
    neg_div, Real.cos_neg, Real.sin_neg, neg_neg, smul_neg, ← neg_smul]

/-- **A turn has determinant one.** Its determinant is the same for t and -t, because the two
turns are conjugate, and their product is one. So the determinant squares to one, and it is
one at t = 0 and continuous. -/
theorem turn_det (t : ℝ) : (turn gam μ ν t).det = 1 := by
  have hsq := gamma_square gam Soft.gam_clifford μ
  rw [hμ, one_smul] at hsq
  have hsym : ∀ s, (turn gam μ ν (-s)).det = (turn gam μ ν s).det := by
    intro s
    rw [← gam_turn_gam hne hμ, Matrix.det_mul, Matrix.det_mul, mul_comm (gam μ).det,
      mul_assoc, ← Matrix.det_mul, hsq, Matrix.det_one, mul_one]
  have h2 : ∀ s, (turn gam μ ν s).det ^ 4 = 1 := by
    intro s
    have h := congrArg Matrix.det (turn_mul_neg hne hμ hν s)
    rw [Matrix.det_mul, hsym, Matrix.det_one] at h
    rw [show (turn gam μ ν s).det ^ 4 = ((turn gam μ ν s).det * (turn gam μ ν s).det) ^ 2 by
      ring, h, one_pow]
  exact eq_one_of_pow_four (turn_continuous μ ν).matrix_det
    (by rw [turn_zero, Matrix.det_one]) h2 t

/-- **The half angle is forced.** Take any continuous family of spin matrices `S t` with
determinant one, starting at the identity, such that each `S t` carries Dirac's momentum
operator to that of the momentum turned by the angle `t` in the plane μν. Then `S t` is
`turn gam μ ν t`. The proof uses the Clifford rule and the fact, checked on the entries of
Dirac's matrices, that any matrix commuting with all four of them is a multiple of the
identity (`commute_gam_scalar`). The determinant and continuity fix the multiple. -/
theorem turn_forced (S : ℝ → DiracMat) (hS : Continuous S) (h0 : S 0 = 1)
    (hdet : ∀ t, (S t).det = 1)
    (hint : ∀ t p, S t * slash gam p =
      slash gam (mix μ ν (Real.cos t) (-Real.sin t) (Real.sin t) p) * S t) (t : ℝ) :
    S t = turn gam μ ν t := by
  set c : ℝ → ℂ := fun s => (turn gam μ ν (-s) * S s) 0 0 with hc
  have hback : ∀ s p, turn gam μ ν (-s) *
      slash gam (mix μ ν (Real.cos s) (-Real.sin s) (Real.sin s) p) =
      slash gam p * turn gam μ ν (-s) := by
    intro s p
    have h := turn_intertwines gam Soft.gam_clifford hne hμ hν s p
    calc turn gam μ ν (-s) * slash gam (mix μ ν (Real.cos s) (-Real.sin s) (Real.sin s) p)
        = turn gam μ ν (-s) * (slash gam (mix μ ν (Real.cos s) (-Real.sin s)
            (Real.sin s) p) * turn gam μ ν s) * turn gam μ ν (-s) := by
          simp only [mul_assoc, turn_mul_neg hne hμ hν, mul_one]
      _ = slash gam p * turn gam μ ν (-s) := by
          rw [← h, ← mul_assoc, turn_neg_mul hne hμ hν, one_mul]
  have hscalar : ∀ s, turn gam μ ν (-s) * S s = c s • (1 : DiracMat) := by
    intro s
    refine commute_gam_scalar _ fun ρ => ?_
    rw [← slash_single gam ρ, mul_assoc, hint, ← mul_assoc, hback, mul_assoc]
  have hform : ∀ s, S s = c s • turn gam μ ν s := by
    intro s
    calc S s = turn gam μ ν s * (turn gam μ ν (-s) * S s) := by
          rw [← mul_assoc, turn_mul_neg hne hμ hν, one_mul]
      _ = c s • turn gam μ ν s := by rw [hscalar, Matrix.mul_smul, mul_one]
  have h4 : ∀ s, c s ^ 4 = 1 := by
    intro s
    have h := hdet s
    rw [hform, Matrix.det_smul, turn_det hne hμ hν, Fintype.card_fin, mul_one] at h
    exact h
  have hcont : Continuous c :=
    (((turn_continuous μ ν).comp continuous_neg).matrix_mul hS).matrix_elem 0 0
  have hc0 : c 0 = 1 := by
    simp only [hc, neg_zero, turn_zero, h0, mul_one, Matrix.one_apply_eq]
  rw [hform, eq_one_of_pow_four hcont hc0 h4, one_smul]

/-- **A full turn changes the sign of a spinor.** For any family as in `turn_forced`, the
spin matrix at the angle 2π is -1, while the turn by 2π leaves every momentum as it was. -/
theorem full_turn_forced (S : ℝ → DiracMat) (hS : Continuous S) (h0 : S 0 = 1)
    (hdet : ∀ t, (S t).det = 1)
    (hint : ∀ t p, S t * slash gam p =
      slash gam (mix μ ν (Real.cos t) (-Real.sin t) (Real.sin t) p) * S t) :
    S (2 * Real.pi) = -1 ∧
      ∀ p, mix μ ν (Real.cos (2 * Real.pi)) (-Real.sin (2 * Real.pi))
        (Real.sin (2 * Real.pi)) p = p := by
  refine ⟨by rw [turn_forced hne hμ hν S hS h0 hdet hint, full_turn], fun p => ?_⟩
  simp [mix]

/-- The hypotheses of `turn_forced` are met: the turns themselves form such a family. -/
theorem turn_is_spin_family :
    Continuous (turn gam μ ν) ∧ turn gam μ ν 0 = 1 ∧ (∀ t, (turn gam μ ν t).det = 1) ∧
      ∀ t p, turn gam μ ν t * slash gam p =
        slash gam (mix μ ν (Real.cos t) (-Real.sin t) (Real.sin t) p) * turn gam μ ν t :=
  ⟨turn_continuous μ ν, turn_zero μ ν, turn_det hne hμ hν,
    turn_intertwines gam Soft.gam_clifford hne hμ hν⟩

end HalfAngle

end FromAxioms.QED
