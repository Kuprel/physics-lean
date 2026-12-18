import math.SealedReadings
import physics.EntropyAxioms
import physics.EntropyReadings
import physics.SlabAxioms
import physics.StorageReadings

namespace Theory
noncomputable section
open Set Filter Topology MeasureTheory Spacelike LightSheets NullSlabFlux
  Axioms EntropyReadings

open SealedReadings
variable {X : Type} [Fintype X]

namespace SealedReadings
open SlabReadings

theorem ray {j : Current} {B : Beam} {L : ℝ} (scan : CurrentScan j B L) :
    RayTest j.withRates B L := by
  refine ⟨scan.length,⟨scan.density,scan.flow,scan.densityRate,scan.flowRate,scan.side⟩,
    fun t x => (scan.time x t).hasDerivAt,fun t x => (scan.space t x).hasDerivAt,
    fun x hx t ht => streams_iff.mpr ⟨scan.forward x hx t ht,scan.speed x hx t ht⟩,
    fun x hx t ht => (gap_iff _).mpr (scan.probe x hx t ht),
    fun x hx => compare_iff.mpr ⟨scan.area x hx,scan.normal x hx⟩,
    fun t ht => mul_eq_zero.mp (scan.sealedEnd t ht)⟩

variable {j : X → Current} {B : X → Beam} {L : X → ℝ}
  (lab : ClosedArray j B L)

include lab in
theorem sides : ∑ y, through (j y).side (L y) = 0 := by
  exact lab.balance

include lab in
theorem transfers : ∃ f : X → X → ℝ,
    ∀ y, through (j y).side (L y) = ∑ z, (f y z - f z y) :=
  (transfers_iff _).mpr lab.balance

include lab in
theorem no_end_flux (y : X) : face (j y).v (L y) = 0 := by
  apply (along (ray (lab.rays y))).end_closed
  intro t ht
  exact (lab.rays y).sealedEnd t ht

variable [MeasurableSpace X] [MeasurableSingletonClass X]

def sweep : Sweep (Measure.count (α := X)) where
  j y := (j y).withRates
  B := B
  L := L
  length y := (lab.rays y).length
  localLaw := Measure.ae_count_iff.mpr fun y => along (ray (lab.rays y))
  finiteSlice := Integrable.of_finite
  finiteProduction := Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite
  finiteArea := Integrable.of_finite

theorem closed_entropy_current :
    (sweep lab).endFlux = 0 ∧ (sweep lab).sideFlux = 0 ∧ (sweep lab).NoLeakage := by
  have he : (sweep lab).endFlux = 0 := by
    simp only [Sweep.endFlux,sweep,integral_count]
    exact Finset.sum_eq_zero fun y _ => no_end_flux lab y
  have hs : (sweep lab).sideFlux = 0 := by
    rw [Sweep.sideFlux,integral_count]
    exact sides (j := j) (L := L) lab
  exact ⟨he,hs,he.le,hs.le⟩

theorem crosses (C : Cones X) {r : X → Set ℝ} {W : ℕ}
    (memory : StorageExperiment (sweep lab) r W) :
    Real.log W ≤ (sweep lab).sheetEntropy :=
  StorageReadings.crosses C memory (closed_entropy_current lab).2.2

theorem area (C : Cones X) {r : X → Set ℝ} {W : ℕ}
    (memory : StorageExperiment (sweep lab) r W) {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (geom : ∀ y, OpticsTest (B y) G (L y)) (flux : ∀ y, beamTest (B y) G ℏ (L y)) :
    Real.log W ≤ ((sweep lab).boundaryArea - (sweep lab).finalArea) / (4 * (G * ℏ)) := by
  obtain ⟨past,_,fit,_,_,_,finite,_⟩ := StorageReadings.localized_record C memory
  exact fit.trans (EntropyReadings.projection (sweep lab) past finite
    (closed_entropy_current lab).2.2 hG hh
    (Measure.ae_count_iff.mpr geom) (Measure.ae_count_iff.mpr flux) Integrable.of_finite)
end SealedReadings
end
end Theory
