import math.ChartSymmetries
import physics.SectorLabels
import physics.Axioms
import physics.FrameReadings
import physics.ExperimentalConditions

namespace Theory.ChartSymmetries
noncomputable section
open RecordSignals Axioms ExperimentalConditions FrameReadings Causality ParticleFrames SignalAccess RodCalibration
  SpinPoincare SpinIrrep SpinLabels ParticleHilbert MomentumSpectrum
  Wigner MeasureTheory Set

variable {F X : Type*} {D : Experiment F X Space}

variable (same : A20 D.prob) (records : EventLocality D)
  (gap : Gap D) (trials : TripReplay D)
  (meter : ℝ → ℝ)

include same records gap trials meter

/-- Conjugate the event action through the reconstructed chart.
Use the actual record front, including both time orientations of the test. -/
theorem symmetry (i : F) (u : Lifted) : Symmetry D (rodReadout D meter) i u := by
  obtain ⟨e,labels,front,_,_,sig⟩ := signal_relay D same records gap trials
  have hc := sig.speed.ne'
  let M : timeKeeping := (projection u).linear.1
  let a := stretch D.limit⁻¹ (ofCoords u.shift)
  let g := poincareMap hc M a
  have hg : g ∈ poincareGroup hc := ⟨M,a,rfl⟩
  obtain ⟨_,flash,rods⟩ := ParticleFrames.model sig.speed
  let b := (e i).trans (g.trans (e i).symm)
  have eq (x : X) : e i (b x) = g (e i x) := by simp [b]
  refine ⟨b,?_,?_,?_⟩
  · intro x
    rw [← labels,← labels,eq]
    simp only [coords,g,a,poincareMap_apply,lorentzPart_apply,map_add,stretch_inv hc,
      toCoords_ofCoords]
    exact add_comm _ _
  · intro x y
    rw [front,front,eq,eq]
    refine ⟨flash.agreement g hg _ _,fun h => ?_⟩
    simpa using flash.agreement g⁻¹ ((poincareGroup hc).inv_mem hg) _ _ h
  · intro x y t s
    unfold rodReadout lengthValue
    simp only [← labels,eq] at t s ⊢
    exact congrArg meter (rods.agree hg t s).symm

variable {m l : ℝ} {μ : Measure (Shell m)} {ν : Measure (Shell l)}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem simple_iff (i : F) (U : Rep μ V) :
    Simple D (rodReadout D meter) i U ↔ Irreducible U := by
  constructor
  · intro h S closed inv
    exact h S closed fun g _ => inv g
  · intro h S closed inv
    exact h S closed fun g => inv g (symmetry same records gap trials meter i g)

theorem same_iff (i : F) (U : Rep μ V) (R : Rep ν W) :
    Same D (rodReadout D meter) i U R ↔ Equivalent U R := by
  constructor
  · rintro ⟨T,eq⟩
    exact ⟨T,fun g => eq g (symmetry same records gap trials meter i g)⟩
  · rintro ⟨T,eq⟩
    exact ⟨T,fun g _ => eq g⟩

theorem irreducible (i : F) (hm : 0 < m) (n : ℕ) (k : ℤ) :
    Simple D (rodReadout D meter) i (μ := ShellMeasure.massive hm) (V := SpinPower.space n) (massiveModel hm n).U ∧
      Simple D (rodReadout D meter) i (light k) :=
  ⟨(simple_iff same records gap trials meter i _).mpr (massive_irreducible hm n),
    (simple_iff same records gap trials meter i _).mpr (light_irreducible k)⟩

theorem labels (i : F) (hm : 0 < m) (hl : 0 < l) (a b : ℕ) (j k : ℤ) :
    (Same D (rodReadout D meter) i (μ := ShellMeasure.massive hm) (ν := ShellMeasure.massive hl)
      (V := SpinPower.space a) (W := SpinPower.space b)
      (massiveModel hm a).U (massiveModel hl b).U ↔ m = l ∧ a = b) ∧
    (Same D (rodReadout D meter) i (light j) (light k) ↔ j = k) := by
  simp only [same_iff same records gap trials meter i, massive_iff, light_iff, and_self]

open scoped ContinuousSpin

theorem continuous_spin (i : F) {t : ℝ} (ht : 0 < t) (s : Bool) :
    Simple D (rodReadout D meter) i (μ := ShellMeasure.light) (V := ContinuousSpin.Fiber)
      (ContinuousSpin.model t s).U ∧
    ∀ f : ContinuousSpin.Space, Continuous fun g => (ContinuousSpin.model t s).U g f :=
  ⟨(simple_iff same records gap trials meter i _).mpr (ContinuousLabels.irreducible ht s),
    ContinuousSpin.continuous t s⟩

theorem continuous_labels (i : F) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (s b : Bool) :
    Same D (rodReadout D meter) i (μ := ShellMeasure.light) (ν := ShellMeasure.light)
      (V := ContinuousSpin.Fiber) (W := ContinuousSpin.Fiber)
      (ContinuousSpin.model t s).U (ContinuousSpin.model u b).U ↔ t = u ∧ s = b :=
  (same_iff same records gap trials meter i _ _).trans (ContinuousLabels.labels ht hu s b)

omit meter

open FutureSpectrum ParticleEnergy AllParticles
open scoped InnerProductSpace

theorem directions (v : SpinFrame.Four) : Direction D v ↔ Observer v := by
  obtain ⟨e,lab,_,_,bit,sig⟩ := signal_relay D same records gap trials
  have dir (i : F) (x y : X) :
      D.relayBit i (x,y) () = 1 ↔ Observer (coords D.limit (D.chart i y - D.chart i x)) := by
    rw [bit,relay_iff sig.speed,beforeC_iff_coords,lab,lab]
    exact and_comm
  constructor
  · rintro ⟨i,x,y,ok,rfl⟩
    exact (dir i x y).mp ok
  · intro hv
    obtain ⟨i,_,_⟩ := trials.moving
    obtain ⟨x,hx⟩ := (e i).surjective 0
    obtain ⟨y,hy⟩ := (e i).surjective (stretch D.limit⁻¹ (ofCoords v))
    have eq : coords D.limit (D.chart i y - D.chart i x) = v := by
      rw [← lab,← lab,hx,hy,sub_zero,coords,stretch_inv sig.speed.ne',toCoords_ofCoords]
    exact ⟨i,x,y,(dir i x y).mpr (eq.symm ▸ hv),eq⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : SharpMass.Action H) (cont : ∀ x, Continuous fun g => U g x)

theorem measured_energies : energies U cont D = ObserverParticles.readings U cont := by
  simp only [energies,ObserverParticles.readings,directions same records gap trials]

/-- All three constructed families have nonnegative energy for the
whole range of clocks picked out by the experiment. -/
theorem positive_energy [CompleteSpace H] {l : Label} (family : Represents U l) :
    PremiseLinks.EnergyFloor (energies U cont D) 0 := by
  rw [measured_energies same records gap trials]
  exact ObserverParticles.family U cont family
end
end Theory.ChartSymmetries
