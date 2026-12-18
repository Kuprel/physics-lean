import math.FiniteSlab
import physics.SealedReadings
import physics.ExperimentalConditions

/-! # Two scans of an isolated slab in its rest frame -/
namespace Theory
noncomputable section
open Real Set MeasureTheory ExperimentalConditions Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings SlabReadings NullStress IsolatedSlab Matrix

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

namespace SlabReadings
open SealedReadings
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem balance (test : ClosedArray j B (fun _ => L)) :
    (∫ y, (B y).entropy L ∂Measure.count) =
      ∫ y, (initial (j y).u L + through (j y).withRates.production L) ∂Measure.count :=
  finite_balance (j := fun y => (j y).withRates) (L := fun _ => L)
    (fun y => SealedReadings.ray (test.rays y)) test.balance

theorem opposing_light_sheets (lab : OpposingScans j k B C L) :
    Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) L :=
  paired (j := fun y => (j y).withRates) (k := fun y => (k y).withRates)
    (fun y => SealedReadings.ray (lab.outward.rays y))
    (fun y => SealedReadings.ray (lab.inward.rays y))
    lab.outward.balance lab.inward.balance lab.sameCell
end SlabReadings

open NullStress SlabReadings in
theorem ExperimentalConditions.StressScan.integrated {T : Stress} {s u : Profile} (scan : StressScan T s u) :
    Integrated T s u :=
  ⟨scan.cont,scan.exchange,scan.flux,scan.force,scan.currentSlope,
    scan.pressureSlope,scan.sideEnergy,scan.sideMomentum,scan.first,scan.second⟩

open NullStress IsolatedSlab Matrix

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

namespace SlabReadings
variable (test : SlabExperiment T s u B C L)

def body (nonneg : 0 ≤ L) : Body (Measure.count (α := X)) L :=
  finiteBody nonneg fun y => (test.cell y).integrated

theorem isolated_rest_frame_slab (nonneg : 0 ≤ L) :
    (body test nonneg).Isolated ∧ AtRest (body test nonneg).momentum ∧ (body test nonneg).Samples B ∧
      (∀ y, ∀ x ∈ Icc 0 L, (C y).T (L-x) = (body test nonneg).T y (x,x)) :=
  ⟨finite_isolated nonneg (fun y => (test.cell y).integrated)
      (fun y t ht => ⟨test.currentEnd y t ht,test.pressureEnd y t ht⟩) test.internal,
    minimizing_iff.mp test.minimum,Measure.ae_count_iff.mpr test.forward,test.backward⟩

omit [MeasurableSingletonClass X] in
include test in
/-- Both energy profiles follow from a single continuous stress field. -/
theorem measured_profiles (lab : OpposingScans j k B C L) (y : X) :
    ContinuousOn (B y).energy (Icc 0 L) ∧ ContinuousOn (C y).energy (Icc 0 L) ∧
    ∀ x ∈ Ioo 0 L, 0 ≤ (C y).energy x :=
  energy_profiles (test.cell y).cont (test.forward y) (test.backward y) (lab.nonneg y)

set_option maxHeartbeats 600000 in
/-- Only a singular terminal cut requires a separate test of shear.
The entire excess over the mass contribution is given by the shear. -/
theorem width_bound {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (lab : OpposingScans j k B C (2*R)) (sample : SlabExperiment T s u B C (2*R))
    (geom : ∀ y, OpticsTest (B y) G (2*R) ∧ OpticsTest (C y) G (2*R))
    (flux : ∀ y, beamTest (B y) G ℏ (2*R) ∧ beamTest (C y) G ℏ (2*R))
    (cut : ∀ y, E229 (B y) (2*R) ∧ E229 (C y) (2*R)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (mass (measuredMomentum T (2*R)) +
        ∫ y, (∫ x in 0..2*R, shearAllowance (B y) (C y) G (2*R) x) ∂Measure.count) / ℏ := by
  rcases isEmpty_or_nonempty X with empty|inh
  · simp [momentum_empty,integral_count,mass,Wigner.interval]
  have length : 0 < 2*R := (lab.outward.rays (Classical.choice inh)).length
  obtain ⟨iso,rest,obs,_⟩ := isolated_rest_frame_slab sample length.le
  refine width_with_shear (D := body sample length.le) (B := B) (C := C) hg hh obs iso rest (opposing_light_sheets lab) ?_
    (fun y => ⟨conditions (geom y).1 (flux y).1,conditions (geom y).2 (flux y).2⟩)
    (fun y => reflected (sample.forward y) (sample.backward y))
  intro y
  obtain ⟨b,c⟩ := lab.profiles y
  obtain ⟨hb,hc,sgn⟩ := measured_profiles sample lab y
  exact ⟨⟨b.unit,b.parallel,hb,(shear_iff_at_cut (geom y).1).mpr (cut y).1,lab.nonneg y⟩,
    ⟨c.unit,c.parallel,hc,(shear_iff_at_cut (geom y).2).mpr (cut y).2,sgn⟩⟩

set_option maxHeartbeats 600000 in
theorem shear_free_width {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (lab : OpposingScans j k B C (2*R)) (sample : SlabExperiment T s u B C (2*R))
    (geom : ∀ y, OpticsTest (B y) G (2*R) ∧ OpticsTest (C y) G (2*R))
    (flux : ∀ y, beamTest (B y) G ℏ (2*R) ∧ beamTest (C y) G ℏ (2*R))
    (straight : ∀ y, ∀ x ∈ Ioo 0 (2*R),
      Raychaudhuri.shear (Raychaudhuri.deformation (B y).J (B y).V x) = 0 ∧
      Raychaudhuri.shear (Raychaudhuri.deformation (C y).J (C y).V x) = 0) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * mass (measuredMomentum T (2*R)) / ℏ := by
  rcases isEmpty_or_nonempty X with empty|inh
  · simp [momentum_empty,integral_count,mass,Wigner.interval]
  have length : 0 < 2*R := (lab.outward.rays (Classical.choice inh)).length
  obtain ⟨iso,rest,obs,_⟩ := isolated_rest_frame_slab sample length.le
  change _ ≤ 2 * π * R * mass (body sample length.le).momentum / ℏ
  refine isolated_body (B := fun y => (B y).withRate) (C := fun y => (C y).withRate)
    obs iso rest hg hh (opposing_light_sheets lab)
    (Measure.ae_count_iff.mpr ?_) (Measure.ae_count_iff.mpr ?_)
    (Measure.ae_count_iff.mpr fun y => reflected (sample.forward y) (sample.backward y))
  · intro y
    have p := (lab.profiles y).1
    exact ⟨conditions (geom y).1 (flux y).1,p.unit,p.parallel,(measured_profiles sample lab y).1,
      lab.nonneg y,fun x hx => (straight y x hx).1⟩
  · intro y
    have p := (lab.profiles y).2
    obtain ⟨_,hc,sgn⟩ := measured_profiles sample lab y
    exact ⟨conditions (geom y).2 (flux y).2,p.unit,p.parallel,hc,sgn,
      fun x hx => (straight y x hx).2⟩
end SlabReadings
end
end Theory
