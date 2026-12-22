import math.FaithfulActions
import math.ModularExtension
import math.PatchCovariance
import math.PatchFlux

/-!
# The local entropy inequality in a transverse product representation

The state can be entangled across the transverse decomposition.
Only one earlier entropy must be finite. The relative modular
powers are implemented by local unitaries for every state.
-/
namespace Theory.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CutEntropy RelativeGraph MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ClosedSubmodule

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

def entropy (x : States E) := (graphs V R P).entropy spectralMeasure x

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {z : X} {B : ℝ → Set X}

def flux (m : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ) (A t : ℝ) :=
  ∫ y in B A, T t y ∂m

def difference (m : Measure X) (B : ℝ → Set X) (T : ℝ → X → ℝ)
    (Q : ℝ → Product H G E) (x : States E) (ℏ : ℝ) (k : ℝ → ℝ) (A : ℝ) :=
  subtracted ℏ (k A) (flux m B T A) (entropy V R (Q A) x)

end
end Theory.NullPatch
