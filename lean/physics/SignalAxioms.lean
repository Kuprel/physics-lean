import math.MassReadings
import math.RecordSignals
import physics.Axioms

/-! # Recorded signals and clocks

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Set SignalAccess Causality Axioms
open scoped NNReal

namespace Axioms
open RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A32. Joint event records distinguish events. -/
def A32 (D : Experiment F X E) : Prop :=
  ∀ x y, (∀ i, D.chart i x = D.chart i y) → x = y

/-- A33. A shared chart position permits a local handoff. -/
def A33 (D : Experiment F X E) : Prop :=
  ∀ i x y, D.chart i x = D.chart i y → D.can i x y

/-- A34. Two successive transfers can be relayed. -/
def A34 (D : Experiment F X E) : Prop :=
  ∀ i x y z, D.can i x y → D.can i y z → D.can i x z

/-- A shared record experiment. Distinct events can be told apart
somewhere. A local handoff and a relay of possible transfers are possible.
Frame independence of the probabilities is the general A22 predicate. -/
structure EventLocality (D : Experiment F X E) : Prop where
  separate : A32 D
  handoff : A33 D
  relay : A34 D

/-- A35. An attainable speed is positive. -/
def A35 (D : Experiment F X E) : Prop :=
  ∃ s, 0 < s ∧ s ∈ D.speeds

/-- A36. The set of attainable speeds is closed. -/
def A36 (D : Experiment F X E) : Prop :=
  IsClosed D.speeds

/-- A37. An observed trip can be replayed at its speed in any direction. -/
def A37 (D : Experiment F X E) : Prop :=
  ∀ i l, 0 < D.elapsed i l → ∀ (v : E),
  ‖v‖ * D.elapsed i l = (D.distance i l : ℝ) →
  ∀ (j : F) (p : E × ℝ) (t : ℝ), 0 < t →
    ∃ x y, D.chart j x = p ∧ D.chart j y - D.chart j x = (t • v,t) ∧ D.can j x y

/-- Reproducible trips. One positive-duration transfer moves a nonzero distance.
Attainable speeds are closed. A positive-duration trip can be replayed
at its measured speed in any direction, from any starting coordinates,
for any positive time. No candidate for a maximum is supplied. -/
structure TripReplay (D : Experiment F X E) : Prop where
  forward : A35 D
  closed : A36 D
  replay : A37 D
end Axioms
end
end Theory
end

section
namespace Theory
noncomputable section
open RecordSignals Axioms FrameReadings Causality ParticleFrames FreeAction
  SignalAccess RodCalibration Set Filter Topology Matrix
open scoped InnerProductSpace

variable {F X : Type*}

/-- A38. The measured rest mass is positive. -/
def Axioms.A38 (m : ℝ) : Prop :=
  0 < m

/-- A39. A timelike displacement has a rest frame. -/
def Axioms.A39 (D : Experiment F X Space) : Prop :=
  ∀ i x y, BeforeC D.limit (D.chart i x) (D.chart i y) →
  ∃ j, (D.chart j y - D.chart j x).1 = 0

/-- A40. The rest action adds over consecutive durations. -/
def Axioms.A40 (S : Event → ℝ) : Prop :=
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → S (0,t+u) = S (0,t) + S (0,u)

/-- A41. The unit rest action fixes the mass scale. -/
def Axioms.A41 (D : Experiment F X Space) (m : ℝ) (S : Event → ℝ) : Prop :=
  S (0,1) = -(m * D.limit^2)

/-- On a straight timelike segment, a rest frame exists. At rest, the
reading adds over consecutive durations. A single unit fixes the mass
scale. The scalar clock axiom supplies measurability. -/
structure Axioms.RestAction (D : Experiment F X Space) (m : ℝ)
    (S : Event → ℝ) : Prop where
  mass : Axioms.A38 m
  rest : Axioms.A39 D
  add : Axioms.A40 S
  unit : Axioms.A41 D m S
end
end Theory
end
