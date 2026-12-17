import FromAxioms.ParticleReadings
import FromAxioms.FiniteHelicity

/-! # Matching ordinary mirrored helicities to calibrated double-cover waves -/
namespace FromAxioms.MirrorReadout
noncomputable section
open RecordSignals SourceNode FrameReadings Causality ParticleFrames SignalAccess
  RodCalibration Wigner Matrix SpinPoincare SpinFrame SpinPower SpinParticle
  SpinLittle SpinOrbit SpinWave ParticleReadings Helicity

variable {F X : Type*} {D : Experiment F X Space}

/-- An ordinary integer helicity has twice that label on the double cover. -/
def Matches {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (D : Experiment F X Space) (U : fullLittleGroup →* Module.End ℂ W)
    (v : W) (n : ℤ) : Prop :=
  Predicts D (fun u x => lightParticle (2*n) u x) 1 ∧
    ∀ t : ℝ, U (rotationM t) v =
      lightParticle (2*n) ⟨0,SpinLift.shear 0 0 * SpinLift.rot t⟩
        (fun _ => 1) lightRay • v

variable (same : A19 D.prob) (records : A19.records D)
  (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D)
  {r : F → X × X → Unit → ℝ} (compare : A19 r) (rod : A19.rod D r)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (U : fullLittleGroup →* Module.End ℂ W)
include same records a20 a21 trials compare rod

theorem match_wave (v : W) (n : ℤ)
    (rot : ∀ t : ℝ, U (rotationM t) v = Complex.exp (-(n * t) * Complex.I) • v) :
    Matches D U v n := by
  constructor
  · apply outputs same records a20 a21 trials compare rod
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
  exact ⟨n,v,hv,match_wave same records a20 a21 trials compare rod U v n first,
    match_wave same records a20 a21 trials compare rod U _ (-n) (by simpa using second),dim⟩

end
end FromAxioms.MirrorReadout
