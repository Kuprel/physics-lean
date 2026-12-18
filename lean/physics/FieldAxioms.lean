import math.FieldLocality
import math.TaggedReadings
import physics.Axioms

/-! # Signals and local fields

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Axioms PremiseLinks LabInterference LocalPairs
open scoped NNReal

open FieldLocality
variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Experiment Frame Site Link) (K : Controls Site E)

/-- A53. A changed binary probability witnesses a link. -/
def Axioms.A53 : Prop :=
  ∀ p q, ∀ r ∈ T.records p q, r.1 ≠ r.2 → Connects T p q

/-- A54. A fringe probability can witness a link even when the
laboratory does not list it in its binary record table. -/
def Axioms.A54 : Prop :=
  ∀ p q, ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
    ∀ z : ℂ, z = 1 ∨ z = Complex.I → phase V z (U x) ≠ phase V z x → Connects T p q

/-- Both detectors use the same spacetime records. -/
def Axioms.FieldDetection : Prop := Axioms.A53 T ∧ Axioms.A54 T K
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Axioms PremiseLinks PulseCausality SpinStatistics
  FieldLocality Matrix

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open TaggedReadings

variable (R : Experiment Frame Site Link) (K : Controls Site G) (Ω : H)
  (D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)

/-- A55. Simultaneity of the two sites. -/
def Axioms.A55 (i : Frame) (p q : Site) : Prop := R.elapsed i p q = 0

/-- A56. Spatial separation in the same frame. -/
def Axioms.A56 (i : Frame) (p q : Site) : Prop := 0 < (R.gap i p q : ℝ)

/-- A57. The remote operator has an adjoint on the given domain. -/
def Axioms.A57 (b d : Module.End ℂ H) : Prop :=
  ∀ u v, inner ℂ u (b v) = inner ℂ (d u) v

/-- A58. Particle contribution in the chosen order. -/
def Axioms.A58 (x : Fin 4 → ℝ) (a b : Module.End ℂ H) : Prop :=
  inner ℂ Ω (a (b Ω)) = (‖κ‖^2 : ℝ) * D x

/-- A59. Antiparticle contribution in the opposite order. -/
def Axioms.A59 (x : Fin 4 → ℝ) (a b : Module.End ℂ H) : Prop :=
  inner ℂ Ω (b (a Ω)) = (ε * ‖lam‖^2 : ℝ) * D (-x)

/-- A60. A single local pulse can be approximated weakly. -/
def Axioms.A60 (p : Site) (a : Module.End ℂ G) : Prop := Observables K p a

/-- Use the same tag splitting and the same two insertions for the
two ordered measurements. Each site must realize its own pulse. -/
def Axioms.TaggedExperiment : Prop :=
  ∃ J : Tags H G, ∀ x, 0 < interval x →
    ∃ p q i, Axioms.A55 R i p q ∧ Axioms.A56 R i p q ∧
    ∃ a b d : Module.End ℂ H,
      Axioms.A57 b d ∧ Axioms.A58 Ω D κ x a b ∧ Axioms.A59 Ω D lam ε x a b ∧
      Axioms.A60 K p (J.flip a) ∧ Axioms.A60 K q (J.remote ζ b)
end
end Theory
end
