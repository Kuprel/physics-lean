import math.EuclideanWordWinding

/-!
# Checks for the winding theory

The examples restate the winding sum and Poisson summation, give the duality `τ ↔ 4π²/τ` of
the torus partition function, restate the dictionary for one coupling, evaluate the area law,
and apply the continuum limit of Wilson's theory with `β = n = k + 1`. The axiom reports cover
the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Flux Theory.EuclideanWord.Winding
open MeasureTheory Filter Topology
open scoped Real

/-- On the circle the winding sum is the sum over the windings `n` of the Brownian weight. -/
example (τ θ : ℝ) : windCircle τ (θ : AddCircle (2 * π)) =
    ∑' n : ℤ, Real.exp (-((θ - 2 * π * n) ^ 2 / (2 * τ))) := rfl

/-- Poisson summation at `τ = 1`: the flux sum is `√(2π)` times the winding sum. -/
example (θ : ℝ) : fluxSum 1 (θ : AddCircle (2 * π)) =
    ((Real.sqrt (2 * π) * windSum 1 θ : ℝ) : ℂ) := by
  rw [fluxSum_coe one_pos θ, jacobiFactor_eq one_pos, div_one]

/-- The torus partition function `Z(τ) = ∑ₘ e^{-τ m²/2}` satisfies
`Z(τ) = √(2π/τ) Z(4π²/τ)`: strong and weak coupling are exchanged. -/
example (τ : ℝ) (hτ : 0 < τ) :
    ∑' m : ℤ, Real.exp (-(τ * ((m : ℝ) ^ 2 / 2))) =
      Real.sqrt (2 * π / τ) * ∑' n : ℤ, Real.exp (-((4 * π ^ 2 / τ) * ((n : ℝ) ^ 2 / 2))) := by
  rw [flux_instanton hτ]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  ring

/-- The winding theory at `τ = 2` has the tables of the continuum flux theory. -/
example (w : List (Symbol ℝ)) :
    (windingTheory 2 two_pos).table w = (u1Limit 2 zero_le_two).table w :=
  tables_agree two_pos w

/-- Two Wilson loops at the same angle in the winding theory at `τ = 1`. -/
example : (windingTheory 1 one_pos).table [some 0, some 0] =
    ((1/4 + Real.exp (-1) / 8 : ℝ) : ℂ) := by
  rw [windingTheory_pair one_pos 0 0, sub_self, Real.cos_zero, mul_one]

/-- Wilson's one-link theory with `β = n = k + 1` converges to the winding theory at
`τ = 1`. -/
example (w : List (Symbol ℝ)) :
    Tendsto (fun k : ℕ => (Abelian.wilson ((k : ℝ) + 1) (by positivity)).table
      (Abelian.spread (k + 1) w)) atTop (𝓝 ((windingTheory 1 one_pos).table w)) := by
  have hβ : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun k => ?_)
    push_cast
    rw [div_self (by positivity)]
  exact wilson_winding (β := fun k : ℕ => (k : ℝ) + 1) (n := fun k => k + 1)
    (fun k => by positivity) (fun k => Nat.le_add_left 1 k) one_pos hβ hn w

#print axioms pathWeight_summable
#print axioms windSum_lower
#print axioms fluxSum_coe
#print axioms windSum_le
#print axioms flux_instanton
#print axioms windCircle_cont
#print axioms fluxSum_coeff
#print axioms windCircle_coeff
#print axioms kfun_fourier
#print axioms op_windU
#print axioms windRP
#print axioms T_fourier
#print axioms U_vac
#print axioms U_T
#print axioms U_A
#print axioms dictionary
#print axioms tables_agree
#print axioms windingTheory_pair
#print axioms wilson_winding
#print axioms lattice_winding
