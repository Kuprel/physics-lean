import FromAxioms.FrameReadings
import FromAxioms.SectorLabels

/-!
# Spin and particle waves in calibrated record charts

The fit uses only the original event labels. Each measured pair admits a
single pair of lifts, up to one reflection. Their relative action on the
constructed waves can be calculated without choosing an unobservable
sheet or postulating that every possible boost is accessible.
-/
namespace FromAxioms.ParticleReadings
noncomputable section
open RecordSignals SourceNode FrameReadings Causality ParticleFrames SignalAccess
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

variable (same : A19 D.prob) (records : A19.records D)
  (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D)
  {r : F → X × X → Unit → ℝ} (compare : A19 r) (rod : A19.rod D r)

local notation "obs" => charts records a20 a21 trials
include same records a20 a21 trials compare rod

theorem double_cover (i j : F) :
    ∃ R : Frame, (R = 1 ∨ R = Helicity.mirror) ∧
    ∃ u : Lifted, u ≠ other u ∧ ∀ v, Fits D i j R v ↔ v = u ∨ v = other u := by
  obtain ⟨sig,rods,_⟩ := rod_calibration same records a20 a21 trials compare rod (by simp)
  obtain ⟨R,p,u,ne,fit⟩ := SpinAccess.readings sig rods (change_mem obs i j)
  refine ⟨R,p,u,ne,fun v => Iff.trans ?_ (fit v)⟩
  constructor
  · intro h q
    obtain ⟨x,rfl⟩ := (obs i).surjective q
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact h x
  · intro h x
    have e := h (obs i x)
    rw [Equiv.trans_apply,Equiv.symm_apply_apply] at e
    exact e

theorem outputs {V : Type*} [SMul ℂ V] (A : Lifted → V → V)
    (z : ℂ) (phase : ∀ u x, A (other u) x = z • A u x) :
    Predicts D A z := by
  intro i j
  obtain ⟨R,p,u,_,fit⟩ := double_cover same records a20 a21 trials compare rod i j
  refine ⟨R,p,u,(fit u).mpr (.inl rfl),fun x y => ?_⟩
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases (fit v).mp hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (phase _ _)
  · rintro (rfl | rfl)
    · exact ⟨u,(fit u).mpr (.inl rfl),rfl⟩
    · exact ⟨other u,(fit _).mpr (.inr rfl),phase u x⟩

theorem projective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Ordinary →* PU E) (cont : Continuous ρ) :
    ∃! f : Lifted →* Unitaries E, (∀ x, Continuous fun g => operator (f g) x) ∧
      (∀ g, (quotient E).π (f g) = ρ (projection g)) ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ Predicts D (fun u x => operator (f u) x) s := by
  obtain ⟨f,⟨hf,eq⟩,unique⟩ := SpinorFrames.spin_lift ρ cont
  obtain ⟨s,hs,sgn⟩ := SpinorFrames.sign ρ f eq
  exact ⟨f,⟨hf,eq,s,hs,outputs same records a20 a21 trials compare rod _ s sgn⟩,
    fun a ha => unique a ⟨ha.1,ha.2.1⟩⟩

variable {m : ℝ}

theorem massive_waves (hm : 0 < m) (n : ℕ) :
    (∀ h : Massive hm, ∀ ψ, SpinParticle.massive hm n ⟨0,h.1⟩ ψ (rest hm) =
      spin hm n h (ψ (rest hm))) ∧
    (∀ g ψ, (∫ v, (energyOf m v)⁻¹ *
      ‖SpinParticle.massive hm n g ψ (shellPoint hm v)‖ ^ 2) =
      ∫ v, (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2) ∧
    Predicts D (fun u x => SpinParticle.massive hm n u x) ((-1:ℂ)^n) := by
  refine ⟨at_rest hm n,SpinParticle.probability hm n,?_⟩
  apply outputs same records a20 a21 trials compare rod
  intro u x
  rw [MeasuredFrames.turn,map_mul,Module.End.mul_apply,massive_sign,map_smul]

theorem spin_labels (hm : 0 < m) (n : ℕ) :
    Module.finrank ℂ (space n) = n+1 ∧
    (∀ (t : ℝ) (ψ : Shell m → space n) (x : Bits n),
      (SpinParticle.massive hm n ⟨0,SpinLift.rot t⟩ ψ (rest hm)).1 x =
        SpinWeights.phase (weight x) t * (ψ (rest hm)).1 x) ∧
    Predicts D (fun u x => SpinParticle.massive hm n u x) ((-1:ℂ)^n) := by
  obtain ⟨_,_,out⟩ := massive_waves same records a20 a21 trials compare rod hm n
  exact ⟨(rest_multiplet hm n).1,spin_projection hm n,out⟩

theorem helicity_labels {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (U : Light →* Module.End ℂ V)
    (unit : ∀ a v, ‖U a v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => U (SpinLittle.move 0 0 t) v) 0)
    (irr : ∀ S : Submodule ℂ V, (∀ a, ∀ x ∈ S, U a x ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ V = 1 ∧ ∃ k : ℤ, (∀ a v, U a v = SpinWave.helicity k a 1 • v) ∧
      Predicts D (fun u x => lightParticle k u x) ((-1:ℂ)^(-k)) := by
  obtain ⟨d,k,e⟩ := light_classification U unit cont irr
  refine ⟨d,k,e,?_⟩
  apply outputs same records a20 a21 trials compare rod
  intro u x
  rw [MeasuredFrames.turn,map_mul,Module.End.mul_apply,massless_sign,map_smul]

/-- The same sheet ambiguity survives completion to square-integrable waves. -/
theorem hilbert (hm : 0 < m) (n : ℕ) (k : ℤ) :
    Predicts D (fun u x => ParticleHilbert.massive hm n u x) ((-1:ℂ)^n) ∧
    Predicts D (fun u x => light k u x) ((-1:ℂ)^(-k)) := by
  constructor
  · apply outputs same records a20 a21 trials compare rod
    intro u x
    rw [MeasuredFrames.turn,map_mul]
    change ParticleHilbert.massive hm n u (ParticleHilbert.massive hm n fullTurn x) = _
    rw [ParticleHilbert.massive_turn,map_smul]
  · apply outputs same records a20 a21 trials compare rod
    intro u x
    rw [MeasuredFrames.turn,map_mul]
    change light k u (light k fullTurn x) = _
    rw [ParticleHilbert.light_turn,map_smul]

omit same records a20 a21 trials compare rod in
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

theorem momentum_frames (hm : 0 < m) (n : ℕ) (k : ℤ)
    (M : Section (rest hm)) (N : Section lightRay) :
    (∃ U : MassiveSpace hm n ≃ₗᵢ[ℂ] MassiveSpace hm n,
      (∀ u f, ⇑(U (ParticleHilbert.massive hm n u (U.symm f))) =ᵐ[ShellMeasure.massive hm]
        formula (SpinPower.spin hm n) M u f) ∧
      Predicts D (fun u x => U (ParticleHilbert.massive hm n u (U.symm x))) ((-1:ℂ)^n)) ∧
    (∃ U : LightSpace ≃ₗᵢ[ℂ] LightSpace,
      (∀ u f, ⇑(U (light k u (U.symm f))) =ᵐ[ShellMeasure.light]
        formula (SpinWave.helicity k) N u f) ∧
      Predicts D (fun u x => U (light k u (U.symm x))) ((-1:ℂ)^(-k))) := by
  obtain ⟨p,q⟩ := hilbert same records a20 a21 trials compare rod hm n k
  obtain ⟨A,a⟩ := massive_equivalent hm n M
  obtain ⟨B,b⟩ := light_equivalent k N
  exact ⟨⟨A,a,transport (V := MassiveSpace hm n)
    (A := fun u x => ParticleHilbert.massive hm n u x) p A⟩,⟨B,b,transport (V := LightSpace)
    (A := fun u x => light k u x) q B⟩⟩

end
end FromAxioms.ParticleReadings
