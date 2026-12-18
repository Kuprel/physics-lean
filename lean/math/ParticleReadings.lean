import math.FrameReadings
import math.SectorLabels

/-!
# Spin and particle waves in calibrated record charts

The fit uses only the original event labels. Each measured pair admits a
single pair of lifts, up to one reflection. Their relative action on the
constructed waves can be calculated without choosing an unobservable
sheet or postulating that every possible boost is accessible.
-/
namespace Theory.ParticleReadings
noncomputable section
open RecordSignals FrameReadings Causality ParticleFrames SignalAccess
  RodCalibration Wigner Matrix SpinPoincare SpinFrame SpinPower SpinParticle
  SpinLittle SpinOrbit SpinWave ParticleHilbert StrongUnitary FrameChange

variable {F X : Type*} {D : Experiment F X Space}

/-- A fit is tested at every physical event, in the measured units. -/
def Fits (D : Experiment F X Space) (i j : F) (R : Frame) (u : Lifted) : Prop :=
  ∀ x, coords D.limit (D.chart j x) = event u (R *ᵥ coords D.limit (D.chart i x))

/-- One lift works for every input wave. The possible output vectors
are determined by it and a single relative phase. -/
def Predicts {V : Type*} [SMul ℂ V] (D : Experiment F X Space)
    (A : Lifted → V → V) (z : ℂ) : Prop :=
  ∀ i j, ∃ R : Frame, (R = 1 ∨ R = Helicity.mirror) ∧ ∃ u : Lifted, Fits D i j R u ∧
    ∀ x y, (∃ v, Fits D i j R v ∧ A v x = y) ↔ y = A u x ∨ y = z • A u x

variable {r : F → X × X → Unit → ℝ}

variable {m : ℝ}

theorem transport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : Lifted → V → V} {z : ℂ} (pred : Predicts D A z) (L : V ≃ₗᵢ[ℂ] V) :
    Predicts D (fun u x => L (A u (L.symm x))) z := by
  intro i j
  obtain ⟨R,p,u,f,e⟩ := pred i j
  refine ⟨R,p,u,f,fun x y => ?_⟩
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases (e (L.symm x) _).mp ⟨v,hv,rfl⟩ with eq | eq
    · exact .inl (congrArg L eq)
    · exact .inr ((congrArg L eq).trans (L.map_smul _ _))
  · rintro (rfl | rfl)
    · exact ⟨u,f,rfl⟩
    · obtain ⟨v,hv,eq⟩ := (e (L.symm x) _).mpr (.inr rfl)
      exact ⟨v,hv,(congrArg L eq).trans (L.map_smul _ _)⟩
end
end Theory.ParticleReadings
