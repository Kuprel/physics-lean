import physics.Axioms
import math.MirrorReadout
import physics.ParticleReadings
import physics.ExperimentalConditions

namespace Theory.MirrorReadout
noncomputable section
open RecordSignals Axioms ExperimentalConditions FrameReadings Causality ParticleFrames SignalAccess
  RodCalibration Wigner Matrix SpinPoincare SpinFrame SpinPower SpinParticle
  SpinLittle SpinOrbit SpinWave ParticleReadings Helicity

variable {F X : Type*} {D : Experiment F X Space}

variable (same : A22 D.prob) (records : EventLocality D)
  (gap : Gap D) (trials : TripReplay D)
  (compare : A22 (rodProbe D))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (U : fullLittleGroup →* Module.End ℂ W)
include same records gap trials compare

theorem match_wave (v : W) (n : ℤ)
    (rot : ∀ t : ℝ, U (rotationM t) v = Complex.exp (-(n * t) * Complex.I) • v) :
    Matches D U v n := by
  constructor
  · apply outputs same records gap trials compare
    intro u x
    rw [MeasuredFrames.turn,map_mul,Module.End.mul_apply,massless_sign,map_smul]
    rw [show -(2*n) = 2*(-n) by ring,_root_.zpow_mul]
    simp
  · intro t
    rw [rot,light_at_ray,mul_one]
    push_cast
    ring_nf

/-- A mirror action on the polarization space remains an extra input.
Both eigenvectors are matched at the same reference ray. -/
theorem reflection [FiniteDimensional ℂ W] [Nontrivial W]
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotationM t) v) 0)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ (n : ℤ) (v : W), v ≠ 0 ∧ Matches D U v n ∧ Matches D U (U mirrorM v) (-n) ∧
      ((n = 0 ∧ Module.finrank ℂ W = 1 ∧ (U mirrorM = 1 ∨ U mirrorM = -1)) ∨
       (n ≠ 0 ∧ Module.finrank ℂ W = 2 ∧ LinearIndependent ℂ ![v,U mirrorM v])) := by
  obtain ⟨n,v,hv,first,second,dim⟩ := FiniteHelicity.mirror_classification U unit turn irr
  exact ⟨n,v,hv,match_wave same records gap trials compare U v n first,
    match_wave same records gap trials compare U _ (-n) (by simpa using second),dim⟩
end
end Theory.MirrorReadout
