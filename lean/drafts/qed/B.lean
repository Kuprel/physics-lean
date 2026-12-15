import Mathlib
import FromAxioms.Soft
import FromAxioms.Spin
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.QED

open Matrix
open FromAxioms.Forces (sgn eta ksq kdot candidate1)
open FromAxioms.Soft (slash dot gam g0 g1 g2 g3)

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
four matrices is a combination of the four matrices, with the metric as the coefficients.
This is the rule for how the components of a spacetime vector change under a small change
of frame. So Dirac's equation has the same form in every frame. -/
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
  have s3 : ∀ x : R, a3 * (a3 * x) = x := fun x => by rw [← mul_assoc, h33, one_mul]
  constructor <;>
  · simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, e10, e20, e30, e21, e31, e32, r10,
      r20, r30, r21, r31, r32, h00, h11, h22, h33, s0, s1, s2, s3, mul_neg, neg_mul, neg_neg,
      mul_one, smul_neg, neg_smul, smul_smul]
    module

end FromAxioms.QED
