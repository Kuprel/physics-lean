import math.FrameReadings
import math.ParticleFrames

/-!
# The free action from a massive rest clock

Only the rate on the rest axis is calibrated. Use the same event
endpoints in a rest frame and in a moving one. The equality of the
resulting actions on the open timelike cone then identifies their
endpoint derivatives in every direction.
-/
namespace Theory
noncomputable section
open RecordSignals FrameReadings Causality ParticleFrames FreeAction
  SignalAccess RodCalibration Set Filter Topology Matrix
open scoped InnerProductSpace

variable {F X : Type*}

namespace MassReadings

def timed (D : Experiment F X Space) (i : F) (z : X × X) :=
  BeforeC D.limit (D.chart i z.1) (D.chart i z.2)

def timeValue (D : Experiment F X Space) (S : Event → ℝ) (i : F) (z : X × X) :=
  S (D.chart i z.2 - D.chart i z.1)

def clockProbe (D : Experiment F X Space) (S : Event → ℝ) :=
  PartialReadings.read (timed D) (timeValue D S)

variable {D : Experiment F X Space}
  {r : F → X × X → Unit → ℝ}
  {m : ℝ} {S : Event → ℝ} {p : F → X × X → Unit → ℝ}

/-- Charges measured by varying the endpoint of the actual clock reading. -/
def Reads (S : Event → ℝ) (u : Event) (P : Space) (H : ℝ) : Prop :=
  ∀ w : Event, HasDerivAt (fun t : ℝ => S (u + t • w)) (⟪P,w.1⟫_ℝ - H*w.2) 0
end MassReadings
end
end Theory
