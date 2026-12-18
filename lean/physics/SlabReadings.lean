import math.SlabReadings
import physics.SealedReadings
import physics.SlabAxioms

namespace Theory
noncomputable section
open Real Set MeasureTheory Axioms Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings

namespace SlabReadings

theorem slab {B C : Beam} {G ℏ L : ℝ} (hG : 0 < G) (b : ProfileTest B L)
    (c : ProfileTest C L) (geom : OpticsTest B G L) (flux : beamTest B G ℏ L) :
    Slab B.withRate G ℏ L (allowance B C G L) := by
  have cont {A : Beam} (h : ProfileTest A L) :
      ContinuousOn (focusingTerm A G) (Icc 0 L) :=
    h.shear.add ((continuousOn_const (c := 8 * π * G)).mul h.energy)
  have rev : ContinuousOn (fun x => focusingTerm C G (L-x)) (Icc 0 L) :=
    (cont c).comp (f := fun x : ℝ => L-x) (s := Icc 0 L)
      (continuousOn_const.sub continuousOn_id)
      (fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  refine ⟨conditions geom flux,b.unit,b.parallel,((cont b).sup rev).div_const (8*π*G),?_⟩
  intro x hx
  refine ⟨add_nonneg (b.sign x hx).2 (mul_nonneg (by positivity) (b.sign x hx).1),?_⟩
  rw [allowance,mul_div_cancel₀ _ (by positivity : 8*π*G ≠ 0)]
  exact le_max_left _ _
end SlabReadings
open SlabReadings

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

namespace SlabReadings
open SealedReadings
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem balance (test : ClosedArray j B (fun _ => L)) :
    (∫ y, (B y).entropy L ∂Measure.count) =
      ∫ y, (initial (j y).u L + through (j y).withRates.production L) ∂Measure.count := by
  have h := (sweep test).balance
  rw [(closed_entropy_current test).1,(closed_entropy_current test).2.1,add_zero,add_zero] at h
  exact h.symm.trans (integral_add (sweep test).finiteSlice (sweep test).finiteProduction).symm

theorem opposing_light_sheets (lab : OpposingScans j k B C L) :
    Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) L := by
  refine ⟨Integrable.of_finite,Integrable.of_finite,?_⟩
  simp only [Beam.entropy_withRate]
  rw [balance lab.outward,balance lab.inward]
  apply integral_congr_ae
  filter_upwards with y
  exact lab.sameCell y

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem budgets {G ℏ : ℝ} (hG : 0 < G) (lab : OpposingScans j k B C L)
    (geom : ∀ y, OpticsTest (B y) G L ∧ OpticsTest (C y) G L)
    (flux : ∀ y, beamTest (B y) G ℏ L ∧ beamTest (C y) G ℏ L) (y : X) :
    Slab (B y).withRate G ℏ L (allowance (B y) (C y) G L) ∧
    Slab (C y).withRate G ℏ L (fun x => allowance (B y) (C y) G L (L-x)) := by
  obtain ⟨b,c⟩ := lab.profiles y
  refine ⟨slab hG b.test c.test (geom y).1 (flux y).1,?_⟩
  have rev : (fun x => allowance (B y) (C y) G L (L-x)) =
      allowance (C y) (B y) G L := by
    funext x
    rw [allowance,allowance,sub_sub_cancel,max_comm]
  rw [rev]
  exact slab hG c.test b.test (geom y).2 (flux y).2
end SlabReadings

open NullStress IsolatedSlab Matrix

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

namespace SlabReadings
variable (test : SlabExperiment T s u B C L)

def body (nonneg : 0 ≤ L) : Body (Measure.count (α := X)) L where
  T := T
  sideE := s
  sideP := u
  length := nonneg
  conservation := Measure.ae_count_iff.mpr fun y => conserved (test.cell y).integrated.test
  finiteE := Integrable.of_finite
  finiteP := fun _ _ => Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite

theorem isolated_rest_frame_slab (nonneg : 0 ≤ L) :
    (body test nonneg).Isolated ∧ AtRest (body test nonneg).momentum ∧ (body test nonneg).Samples B ∧
      (∀ y, ∀ x ∈ Icc 0 L, (C y).T (L-x) = (body test nonneg).T y (x,x)) := by
  refine ⟨(body test nonneg).isolated (Measure.ae_count_iff.mpr fun y t ht =>
      ⟨test.currentEnd y t ht,test.pressureEnd y t ht⟩) ?_,
    minimizing_iff.mp test.minimum,
    Measure.ae_count_iff.mpr fun y x hx => test.forward y x hx,
    fun y x hx => test.backward y x hx⟩
  rw [Body.sideFlux,integral_count]
  change (∑ y, through (s y - u y) L) = 0
  exact test.internal

/-- The excess of the common allowance over the measured null
stress stays explicit in the width estimate. -/
theorem width_bound {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (lab : OpposingScans j k B C (2*R)) (sample : SlabExperiment T s u B C (2*R))
    (geom : ∀ y, OpticsTest (B y) G (2*R) ∧ OpticsTest (C y) G (2*R))
    (flux : ∀ y, beamTest (B y) G ℏ (2*R) ∧ beamTest (C y) G ℏ (2*R)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (mass (measuredMomentum T (2*R)) +
        ∫ y, ((∫ x in 0..2*R, allowance (B y) (C y) G (2*R) x) -
          (∫ x in 0..2*R, (B y).energy x)) ∂Measure.count) / ℏ := by
  rcases isEmpty_or_nonempty X with empty|inh
  · simp [momentum_empty,integral_count,mass,Wigner.interval]
  have length : 0 < 2*R := (lab.outward.rays (Classical.choice inh)).length
  obtain ⟨iso,rest,obs,_⟩ := isolated_rest_frame_slab sample length.le
  have h := corrected (B := fun y => (B y).withRate) (C := fun y => (C y).withRate)
    obs hg hh (opposing_light_sheets lab)
    (fun y => allowance (B y) (C y) G (2*R))
    (Measure.ae_count_iff.mpr fun y => (budgets hg lab geom flux y).1)
    (Measure.ae_count_iff.mpr fun y => (budgets hg lab geom flux y).2)
    Integrable.of_finite
  rw [rest_value rest,iso.1,iso.2,add_zero,sub_zero] at h
  exact h

omit [MeasurableSingletonClass X] in
include test in
theorem reflected (y : X) (x : ℝ) (hx : x ∈ Icc 0 L) :
    (C y).energy x = (B y).energy (L-x) := by
  have h : L-x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have outward := test.forward y (L-x) h
  have inward := test.backward y (L-x) h
  rw [sub_sub_cancel] at inward
  rw [Beam.energy,Beam.energy,inward,outward]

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
    (Measure.ae_count_iff.mpr (reflected (B := B) (C := C) sample))
  · intro y
    have p := (lab.profiles y).1.test
    exact ⟨conditions (geom y).1 (flux y).1,p.unit,p.parallel,p.energy,
      fun x hx => (p.sign x hx).1,fun x hx => (straight y x hx).1⟩
  · intro y
    have p := (lab.profiles y).2.test
    exact ⟨conditions (geom y).2 (flux y).2,p.unit,p.parallel,p.energy,
      fun x hx => (p.sign x hx).1,fun x hx => (straight y x hx).2⟩
end SlabReadings
end
end Theory
