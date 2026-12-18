import math.AxialParametrix
import math.AxialMeasure
import math.ChiralRegulator

/-!
# Variation of the action and an independent constant-field check

Strip off the common factor i in the infinitesimal rotation. The
antisymmetry of the massless slash part leaves the derivative of the
local angle and the explicit mass term. In a constant field the two
Landau sums give an independent normalization and orientation check.
-/
namespace Theory.Axial
open QEDScattering (SpinMatrix)
open QEDLoop (γ parity)
open Filter ChiralRegulator
open scoped Topology Real
noncomputable section

def slash (u : Index → SpinMatrix) := ∑ i, γ i * u i

/-- u are the covariant derivatives of ψ and a is the gradient of the
local rotation angle θ at the insertion. -/
theorem action_variation (ψ : SpinMatrix) (u : Index → SpinMatrix) (a : Index → ℂ)
    (θ m : ℂ) :
    θ • (parity * (slash u + m • ψ)) +
      (slash (fun i => a i • (parity * ψ) + θ • (parity * u i)) + m • θ • (parity * ψ)) =
    (∑ i, a i • (γ i * (parity * ψ))) + (2*m*θ) • (parity * ψ) := by
  have h : slash (fun i => a i • (parity * ψ) + θ • (parity * u i)) =
      (∑ i, a i • (γ i * (parity * ψ))) - θ • (parity * slash u) := by
    simp only [slash,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum,Finset.sum_add_distrib,
      Finset.smul_sum,← Matrix.mul_assoc,anti,Matrix.neg_mul,smul_neg,
      Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [h,Matrix.mul_add,Matrix.mul_smul]
  module

/-- A vector rotation gives only the current, including for nonzero mass. -/
theorem vector_variation (ψ : SpinMatrix) (u : Index → SpinMatrix) (a : Index → ℂ)
    (θ m : ℂ) :
    (-θ) • (slash u + m • ψ) +
      (slash (fun i => a i • ψ + θ • u i) + m • θ • ψ) =
    (∑ i, a i • (γ i * ψ)) := by
  have h : slash (fun i => a i • ψ + θ • u i) =
      (∑ i, a i • (γ i * ψ)) + θ • slash u := by
    simp only [slash,Matrix.mul_add,Matrix.mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  rw [h]
  module

def uniform (a b : ℝ) : Form := fun i j =>
  if (i,j) = (0,1) then a else if (i,j) = (1,0) then -a else
  if (i,j) = (2,3) then b else if (i,j) = (3,2) then -b else 0

theorem landau {τ : ℝ} (hτ : 0 < τ) (q a b : ℝ) :
    Tendsto (fun n => 2 * (plane τ (q*a) n / (2*π)) * (plane τ (q*b) n / (2*π)))
      atTop (𝓝 (density q (uniform a b))) := by
  have h : density q (uniform a b) = 2 * (q*a/(2*π)) * (q*b/(2*π)) := by
    simp +decide [density,uniform,pf]
    ring
  rw [h]
  exact (((index_limit hτ (q*a)).div_const _).const_mul _).mul
    ((index_limit hτ (q*b)).div_const _)

end
end Theory.Axial
