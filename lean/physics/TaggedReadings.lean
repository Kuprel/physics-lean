import math.TaggedReadings
import physics.Axioms
import physics.ExperimentalConditions
import physics.PulseCausality

namespace Theory
noncomputable section
open Filter Topology Axioms ExperimentalConditions PremiseLinks PulseCausality SpinStatistics
  FieldLocality Matrix

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open TaggedReadings

variable (R : Experiment Frame Site Link) (K : Controls Site G) (Ω : H)
  (D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)

namespace TaggedReadings

variable {D κ lam ε ζ} {C : (Fin 4 → ℝ) → ℂ}

theorem realizes (lab : TaggedExperiment R K Ω D κ lam ε ζ)
    (mode : GivenField C D κ lam ε ζ) (c : ℝ) :
    Realizes R K Ω c ζ C := by
  obtain ⟨J,cal⟩ := lab
  intro x hx
  obtain ⟨p,q,i,t,g,a,b,d,adj,ab,ba,first,second⟩ := cal x hx
  have left (v : H) : J.flip a (J.lo v) = J.hi (a v) := by
    simp [Tags.flip,J.low]
  have right (v : H) : J.remote ζ b (J.lo v) = J.lo (b v) := by
    simp [Tags.remote,J.low]
  have sign (v : H) : J.remote ζ b (J.hi v) = -(ζ : ℂ) • J.hi (b v) := by
    simp [Tags.remote,J.high]
  unfold E28 at t
  refine ⟨p,q,⟨i,by rw [t,mul_zero]; exact g⟩,a,b,J.lo,J.hi,J.flip a,
    J.remote ζ b,J.remote ζ d,?_,first,second,J.adjoint ζ adj,left,right,sign,?_⟩
  · intro u v e
    have eq := congrArg J.split e
    rw [J.high,J.high] at eq
    exact congrArg Prod.snd eq
  · unfold E31 at ab
    unfold E32 at ba
    rw [mode.form,inner_add_right,inner_smul_right,ab,ba]
    push_cast
    ring

/-- Apply the two insertions at the common speed supplied by A22.
The calibration has no exchange or commutativity premise. -/
theorem exchange (lab : TaggedExperiment R K Ω D κ lam ε ζ)
    (forward : A21 R.dt) (record : FieldDetection R K) (speed : A22 R.dt R.dist)
    (mode : GivenField C D κ lam ε ζ)
    (inv : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1) :
    Microcausal C ∧ ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖ := by
  obtain ⟨c,_,_,applyTest⟩ :=
    free_statistics R K Ω forward record speed C D κ lam ε ζ mode inv hε hζ
  exact applyTest (realizes R K Ω lab mode c)
end TaggedReadings
end
end Theory
