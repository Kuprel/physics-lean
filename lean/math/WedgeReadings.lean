import math.GaussianReadings
import math.ObserverReadings
import math.BisognanoWichmann

/-!
# From scalar packet intensities to the thermal wedge algebra

A detector measures compact frequency packets. Invariance of those real
readings determines a measure. Repeatability of filtered energies puts
its support in the forward cone. The construction then supplies a Hilbert
space and Weyl operators for the entire wedge test space.
-/
namespace Theory
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation WeylVacuum
  MeasureTheory
open scoped Real ComplexConjugate ComplexOrder

namespace WedgeReadings
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {read : (X → ℝ) → ℝ}

def turn : X ≃ₜ X where
  toFun := transverse
  invFun := transverse
  left_inv := by intro p; simp [transverse]
  right_inv := by intro p; simp [transverse]
  continuous_toFun := by unfold transverse; fun_prop
  continuous_invFun := by unfold transverse; fun_prop

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}

variable (S : Spectrum)

def covariance : Test →+ Test →+ ℂ where
  toFun f := {
    toFun := cov S f
    map_zero' := by simp [cov,packet]
    map_add' := fun g h => sum_right S g h f }
  map_zero' := by
    apply AddMonoidHom.ext
    intro g
    simp [cov,packet]
  map_add' f g := by
    apply AddMonoidHom.ext
    intro h
    exact sum_left S f g h

/-- A finite quadratic form in the two-point readings is an integral of
positive rank-one forms. The interchange only uses pair integrability. -/
theorem positive : (Matrix.of fun f g => covariance S f g).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => (hermitian S j i).symm),fun x => ?_⟩
  let q := fun i j p => star (x i) * (conj (packet i p 0) * packet j p 0) * x j
  have hi (i j) : Integrable (q i j) S.μ :=
    ((finite_pair S i j).const_mul _).mul_const _
  have h : 0 ≤ ∫ p, ∑ i ∈ x.support, ∑ j ∈ x.support, q i j p ∂S.μ := by
    letI : OrderClosedTopology ℂ := Complex.orderClosedTopology
    apply integral_nonneg
    intro p
    exact (GaussianReadings.rank_one (fun f : Test => packet f p 0)).2 x
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)] at h
  simp only [q,integral_mul_const,integral_const_mul] at h
  exact h

structure Realized (S : Spectrum) where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  state : Vacuum S E

attribute [instance] Realized.norm Realized.space Realized.complete
end WedgeReadings
end
end Theory
