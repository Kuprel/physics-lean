import math.BitBall

/-!
# Counting the measured ball and reading qubit probabilities

Fix the dimension using the pair experiment. The counting argument
does not choose a new chart for the original preparations or tests.
-/
namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory Laboratory Reconstruction
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise RealInnerProductSpace ComplexOrder

namespace BitBall
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The density operator in the coordinates of the measured ball. -/
def density (x : E) := Qubit.ρ (x 0) (x 1) (x 2)

theorem radius (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, sq]

theorem positive (x : E) : (density x).PosSemidef ↔ x ∈ closedBall 0 1 := by
  rw [density, Qubit.ρ_posSemidef_iff, ← radius, mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem densities : BijOn density (closedBall 0 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ | X.PosSemidef ∧ X.trace = 1} := by
  refine ⟨fun x hx => ⟨(positive x).mpr hx,Qubit.ρ_trace ..⟩,?_,?_⟩
  · intro x _ y _ eq
    obtain ⟨h₀,h₁,h₂⟩ := Qubit.ρ_injective eq
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro X ⟨psd,tr⟩
    obtain ⟨⟨a,b,c⟩,h,-⟩ := Qubit.hermitian_trace_one X psd.isHermitian tr
    let x : E := !₂[a,b,c]
    have eq : density x = X := h.symm
    exact ⟨x,(positive x).mp (eq.symm ▸ psd),eq⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : ModelOperations.Operations V}
  {K : V →ᵃ[ℝ] E}

/-- In one chart the states exhaust the density matrices, pure states
are projectors, and each separating test reads the trace against its pole. -/
structure QubitReadings (O : ModelOperations.Operations V) (K : V →ᵃ[ℝ] E) : Prop where
  states : BijOn (density ∘ K) O.states {X | X.PosSemidef ∧ X.trace = 1}
  pure : ∀ x ∈ O.states, x ∈ O.states.extremePoints ℝ ↔ density (K x) * density (K x) = density (K x)
  trace : ∀ e ∈ O.effects, ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 1 → e y = 0 →
    ∀ z ∈ O.states, (density (K x) * density (K z)).trace = (e z : ℂ)

theorem Represents.qubit (h : Represents O K) : QubitReadings O K := by
  refine ⟨densities.comp h.states,?_,?_⟩
  · intro x hx
    rw [← h.states.injOn.mem_image_iff (show O.states.extremePoints ℝ ⊆ O.states from extremePoints_subset) hx, h.pure,
      mem_sphere, dist_zero_right, density, Qubit.ρ_pure_iff, ← radius]
    constructor <;> intro r <;> nlinarith [norm_nonneg (K x)]
  · intro e he x hx y hy yes no z hz
    rw [density, density, Qubit.born_rule, h.probability e he x hx y hy yes no z hz]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
end BitBall
end
end Theory
