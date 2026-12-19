import math.EnergyTests
import physics.Axioms

namespace Theory.EnergyTests
noncomputable section
open Set Filter Topology Axioms

variable {G : Type*} {s : G → Set ℝ}

/-- A large-copy comparison is sufficient. The observed energies need
not be exactly additive, and the comparison need only hold eventually. -/
theorem rate (floor : A24 s) (g : G) (a : ℕ → ℝ) {x : ℝ}
    (trial : ∀ᶠ n in atTop, ∃ e ∈ s g, e ≤ a n)
    (lim : Tendsto (fun n => a n / (n:ℝ)) atTop (𝓝 x)) : 0 ≤ x :=
  TrialBounds.rate_nonnegative (floor g) tendsto_natCast_atTop_atTop trial.frequently lim

theorem copies (floor : A24 s) (g : G) (vac x : ℝ) (error : ℕ → ℝ)
    (sublinear : Tendsto (fun n => error n / (n:ℝ)) atTop (𝓝 0))
    (trial : ∀ᶠ n : ℕ in atTop, ∃ e ∈ s g, e ≤ vac + n * x + error n) : 0 ≤ x :=
  TrialBounds.slope_of_trials (floor g) tendsto_natCast_atTop_atTop vac error sublinear
    trial.frequently

/-- The frame comparison determines the action on any separating
family of readings. The set of transformations being compared must be
identified physically. This does not introduce a gauge group into A20. -/
theorem action {I J W Y : Type*} (change : I → W → W) (value : W → Y)
    (test : Y → J → ℝ) (separates : Function.Injective test) (base : I)
    (id : ∀ w, change base w = w)
    (same : A20 (fun i w => test (value (change i w)))) (i : I) (w : W) :
    value (change i w) = value w := by
  apply separates
  funext j
  simpa only [id] using same i base w j

/-- An arbitrary bounded-below spectrum can be compared with a
quadratic energy plus a constant at every trial amplitude. Any negative
direction would violate the same lower bound at large amplitude. -/
theorem stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (floor : A24 s) (g : G) (vac : ℝ) (B : E →ₗ[ℝ] E) (symm : B.IsSymmetric)
    (trial : ∀ x, ∃ e ∈ s g, e ≤ vac + inner ℝ (B x) x) : FiniteGap.Stable B :=
  ⟨symm, (quadratic_iff B).mp (TrialBounds.lower_of_trials (floor g) trial)⟩
end
end Theory.EnergyTests
