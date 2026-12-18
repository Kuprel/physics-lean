import math.CanonicalDomains
import math.WeylScale
import physics.Scales

/-!
# Euclidean canonical pairs in SI units

The scale used below is the reduced Planck constant calculated from C2.
The representation hypotheses are explicit. They are not derived from a
numerical choice of units.
-/
namespace Theory.CanonicalUnits
open Scales MeasureTheory Complex Weyl.Model CanonicalDomains
open scoped InnerProductSpace
noncomputable section

theorem reduced_planck_pos : 0 < hbar_SI := by
  unfold hbar_SI QEDCoulomb.planckSI
  positivity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Physical displacement variables in the symmetric Weyl convention. -/
theorem physical_weyl (W : X → X → H ≃ₗᵢ[ℂ] H)
    (zero : ∀ v, W 0 0 v = v)
    (law : ∀ q p r s v, W q p (W r s v) =
      exp (↑((⟪p,r⟫_ℝ - ⟪q,s⟫_ℝ) / (2*hbar_SI)) * I) • W (q+r) (p+s) v)
    (reg : ∀ q p v, Continuous (fun t : ℝ => W (t • q) (t • p) v))
    (irr : ∀ L : Submodule ℂ H, IsClosed (L : Set H) →
      (∀ q p, ∀ v ∈ L, W q p v ∈ L) → L = ⊥ ∨ L = ⊤) :
    ∃ U : H ≃ₗᵢ[ℂ] Space X, ∀ q p v,
      ⇑(U (W q p v)) =ᵐ[volume] fun x =>
        exp (↑(⟪p,x - (1/2 : ℝ) • q⟫_ℝ / hbar_SI) * I) * U v (x-q) :=
  scaled_weyl reduced_planck_pos.ne' W zero law reg irr

/-- The domain and action of physical momentum in direction v. -/
theorem momentum_graph (v : X) (f d : Space X) :
    (f,(-I * hbar_SI) • d) ∈ (P hbar_SI v).graph ↔ WeakDerivative v f d :=
  derivative_graph reduced_planck_pos.ne' v f d

/-- With the physical exponent exp(-iaP/ℏ), the shift is precisely av. -/
theorem displacement (a : ℝ) (v : X) (u : Space X) :
    ⇑((shiftGroup hbar_SI v).U (a / hbar_SI) u) =ᵐ[volume] fun x => u (x - a • v) := by
  simpa only [div_mul_cancel₀ _ reduced_planck_pos.ne'] using
    translations hbar_SI v (a / hbar_SI) u

end
end Theory.CanonicalUnits
