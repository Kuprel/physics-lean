import math.FrameReadings
import math.SectorLabels

/-!
# Symmetries of the measured event tests

Describe a motion by its effect on event labels, the observed signal
front and the simultaneous rod tests. These are symmetries of data.
They need not all be available as actual changes between laboratory
frames. Invariance under just the available subgroup would be weaker.
-/
namespace Theory.ChartSymmetries
noncomputable section
open RecordSignals FrameReadings Causality ParticleFrames SignalAccess RodCalibration
  SpinPoincare SpinIrrep SpinLabels ParticleHilbert MomentumSpectrum
  Wigner MeasureTheory Set

variable {F X : Type*} {D : Experiment F X Space} {r : F → X × X → Unit → ℝ}

/-- The motion must be realizable as a permutation of events that
preserves eligibility for a fastest trip and the calibrated rod readings. -/
def Symmetry (D : Experiment F X Space) (r : F → X × X → Unit → ℝ)
    (i : F) (u : Lifted) : Prop :=
  ∃ b : Equiv.Perm X,
    (∀ x, coords D.limit (D.chart i (b x)) = event u (coords D.limit (D.chart i x))) ∧
    (∀ x y, Front (D.can i) x y ↔ Front (D.can i) (b x) (b y)) ∧
    ∀ x y, (D.chart i y - D.chart i x).2 = 0 → (D.chart i (b y) - D.chart i (b x)).2 = 0 →
      r i (x,y) () = r i (b x,b y) ()

variable {m l : ℝ} {μ : Measure (Shell m)} {ν : Measure (Shell l)}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def Simple (D : Experiment F X Space) (r : F → X × X → Unit → ℝ)
    (i : F) (U : Rep μ V) : Prop :=
  ∀ S : Submodule ℂ (Lp V 2 μ), IsClosed (S : Set (Lp V 2 μ)) →
    (∀ g, Symmetry D r i g → ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤

def Same (D : Experiment F X Space) (r : F → X × X → Unit → ℝ) (i : F)
    (U : Rep μ V) (R : Rep ν W) : Prop :=
  ∃ T : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 ν, ∀ g, Symmetry D r i g → ∀ f, T (U g f) = R g (T f)

open scoped ContinuousSpin

open FutureSpectrum ParticleEnergy AllParticles
open scoped InnerProductSpace

/-- A possible direction for an observer's clock, read using the relay
bit and the original chart labels. -/
def Direction (D : Experiment F X Space) (v : SpinFrame.Four) : Prop :=
  ∃ i x y, D.relayBit i (x,y) () = 1 ∧
      coords D.limit (D.chart i y - D.chart i x) = v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : SharpMass.Action H) (cont : ∀ x, Continuous fun g => U g x)

def energies (D : Experiment F X Space) : Set ℝ :=
  {e | ∃ v, Direction D v ∧ ∃ x : (Stone.generator (worldline U cont v)).domain,
    x.val ≠ 0 ∧ e = (⟪x.val, Stone.generator (worldline U cont v) x⟫_ℂ).re / ‖x.val‖ ^ 2}
end
end Theory.ChartSymmetries
