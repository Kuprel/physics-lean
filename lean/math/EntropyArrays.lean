import math.SlabSignals

/-!
# Entropy balance for finite families of light rays

The raywise balance implies the integrated law with counting measure.
Side currents need only cancel in total. Opposing sheets may even have
different numbers of rays if their sums of initial and produced entropy agree.
-/
namespace Theory.SealedReadings
noncomputable section
open MeasureTheory Set Spacelike LightSheets NullSlabFlux BekensteinMass

theorem RayTest.no_end_flux {j : Current} {B : Beam} {L : ℝ} (h : RayTest j B L) :
    face j.v L = 0 :=
  (along h).end_closed fun t ht => mul_eq_zero.mpr (h.endFace t ht)

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {j k : X → Current} {B C : X → Beam} {L : X → ℝ}

def finiteSweep (rays : ∀ y, RayTest (j y) (B y) (L y)) :
    Sweep (Measure.count (α := X)) where
  j := j
  B := B
  L := L
  length y := (rays y).length
  localLaw := Measure.ae_count_iff.mpr fun y => along (rays y)
  finiteSlice := Integrable.of_finite
  finiteProduction := Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite
  finiteArea := Integrable.of_finite

theorem closed_sweep (rays : ∀ y, RayTest (j y) (B y) (L y))
    (side : ∑ y, through (j y).side (L y) = 0) :
    (finiteSweep rays).endFlux = 0 ∧ (finiteSweep rays).sideFlux = 0 ∧
      (finiteSweep rays).NoLeakage := by
  have he : (finiteSweep rays).endFlux = 0 := by
    simp only [Sweep.endFlux,finiteSweep,integral_count]
    exact Finset.sum_eq_zero fun y _ => (rays y).no_end_flux
  have hs : (finiteSweep rays).sideFlux = 0 := by
    rw [Sweep.sideFlux,integral_count]
    exact side
  exact ⟨he,hs,he.le,hs.le⟩

theorem finite_balance (rays : ∀ y, RayTest (j y) (B y) (L y))
    (side : ∑ y, through (j y).side (L y) = 0) :
    (∫ y, (B y).entropy (L y) ∂Measure.count) =
    ∫ y, (initial (j y).u (L y) + through (j y).production (L y)) ∂Measure.count := by
  obtain ⟨he,hs,_⟩ := closed_sweep rays side
  have h := (finiteSweep rays).balance
  rw [he,hs,add_zero,add_zero] at h
  exact h.symm.trans
    (integral_add (finiteSweep rays).finiteSlice (finiteSweep rays).finiteProduction).symm

/-- The two arrays may have unrelated transverse labels and lengths. -/
theorem equal_entropy {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {k : Y → Current} {C : Y → Beam} {M : Y → ℝ}
    (outward : ∀ y, RayTest (j y) (B y) (L y))
    (inward : ∀ y, RayTest (k y) (C y) (M y))
    (left : ∑ y, through (j y).side (L y) = 0)
    (right : ∑ y, through (k y).side (M y) = 0)
    (same : (∑ y, (initial (j y).u (L y) + through (j y).production (L y))) =
      ∑ y, (initial (k y).u (M y) + through (k y).production (M y))) :
    (∫ y, (B y).entropy (L y) ∂Measure.count) = ∫ y, (C y).entropy (M y) ∂Measure.count := by
  rw [finite_balance outward left,finite_balance inward right,integral_count,integral_count]
  exact same

theorem paired {l : ℝ}
    (outward : ∀ y, RayTest (j y) (B y) l)
    (inward : ∀ y, RayTest (k y) (C y) l)
    (left : ∑ y, through (j y).side l = 0)
    (right : ∑ y, through (k y).side l = 0)
    (same : ∀ y, initial (j y).u l + through (j y).production l =
      initial (k y).u l + through (k y).production l) :
    Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) l := by
  refine ⟨Integrable.of_finite,Integrable.of_finite,?_⟩
  simp only [Beam.entropy_withRate]
  exact equal_entropy (L := fun _ => l) (M := fun _ => l) outward inward left right
    (Finset.sum_congr rfl (fun y _ => same y))

end
end Theory.SealedReadings
