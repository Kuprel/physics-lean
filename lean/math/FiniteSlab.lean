import math.SlabProfiles
import math.EntropyArrays

/-!
# From finite stress balances to an entropy bounds in arbitrary frames

The two sheets can share a stress profile while their shear differs.
In that case the correction to the mass bound is the integral of the
larger squared shear at corresponding points of the two sheets.
-/
namespace Theory.SlabReadings
noncomputable section
open Real Set MeasureTheory Spacelike LightSheets NullSlabFlux Bekenstein
  BekensteinMass EntropyReadings NullStress IsolatedSlab Matrix

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile} {L G ℏ R : ℝ} {B C : X → Beam}

def finiteBody (length : 0 ≤ L) (cell : ∀ y, Integrated (T y) (s y) (u y)) :
    Body (Measure.count (α := X)) L where
  T := T
  sideE := s
  sideP := u
  length := length
  conservation := Measure.ae_count_iff.mpr fun y => conserved (cell y).test
  finiteE := Integrable.of_finite
  finiteP := fun _ _ => Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite

theorem finite_isolated (length : 0 ≤ L) (cell : ∀ y, Integrated (T y) (s y) (u y))
    (endFace : ∀ y, ∀ t ∈ Icc 0 L, current (T y) (t,L) = 0 ∧ pressure (T y) (t,L) = 0)
    (side : ∑ y, through (s y - u y) L = 0) : (finiteBody length cell).Isolated := by
  apply (finiteBody length cell).isolated (Measure.ae_count_iff.mpr endFace)
  rw [Body.sideFlux,integral_count]
  exact side

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Any system of internal directed transfers has zero net side flux. -/
theorem internal_iff (s u : X → Profile) (L : ℝ) :
    (∑ y, through (s y - u y) L = 0) ↔
    ∃ f : X → X → ℝ, ∀ y, through (s y - u y) L = ∑ z, (f y z - f z y) :=
  (SealedReadings.transfers_iff _).symm

variable {D : Body (Measure.count (α := X)) (2*R)}

/-- Null component of four-momentum after subtracting outward transfers.
No choice of rest frame or isolation of the slab is required. -/
def netEnergy (D : Body (Measure.count (α := X)) (2*R)) :=
  D.momentum 0 - D.momentum 1 - (D.endFlux + D.sideFlux)

omit [Fintype X] [MeasurableSingletonClass X] in
theorem netEnergy_rest (iso : D.Isolated) (rest : AtRest D.momentum) :
    netEnergy D = mass D.momentum := by
  rw [netEnergy,rest_value rest,iso.1,iso.2,add_zero,sub_zero]

theorem width_with_flux (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples B)
    (pair : Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (B y) (2*R) ∧ ProfileTest (C y) (2*R))
    (optics : ∀ y, (B y).withRate.Conditions G ℏ (2*R) ∧
      (C y).withRate.Conditions G ℏ (2*R)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (netEnergy D +
        ∫ y, ((∫ x in 0..2*R, allowance (B y) (C y) G (2*R) x) -
          (∫ x in 0..2*R, (B y).energy x)) ∂Measure.count) / ℏ := by
  have both := fun y => budgets hg (profiles y).1 (profiles y).2 (optics y).1 (optics y).2
  have h := corrected (B := fun y => (B y).withRate) (C := fun y => (C y).withRate)
    obs hg hh pair (fun y => allowance (B y) (C y) G (2*R))
    (Measure.ae_count_iff.mpr fun y => (both y).1)
    (Measure.ae_count_iff.mpr fun y => (both y).2)
    Integrable.of_finite
  exact h

theorem finite_width (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples B)
    (iso : D.Isolated) (rest : AtRest D.momentum)
    (pair : Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (B y) (2*R) ∧ ProfileTest (C y) (2*R))
    (optics : ∀ y, (B y).withRate.Conditions G ℏ (2*R) ∧
      (C y).withRate.Conditions G ℏ (2*R)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (mass D.momentum +
        ∫ y, ((∫ x in 0..2*R, allowance (B y) (C y) G (2*R) x) -
          (∫ x in 0..2*R, (B y).energy x)) ∂Measure.count) / ℏ := by
  rw [← netEnergy_rest iso rest]
  exact width_with_flux hg hh obs pair profiles optics

def shearAllowance (B C : Beam) (G L x : ℝ) :=
  max (shearCost B x) (shearCost C (L-x)) / (8 * π * G)

theorem shear_correction {B C : Beam} (hG : 0 < G) (len : 0 ≤ L)
    (rev : ∀ x ∈ Icc 0 L, C.energy x = B.energy (L-x))
    (energy : ContinuousOn B.energy (Icc 0 L))
    (cost : ContinuousOn (allowance B C G L) (Icc 0 L)) :
    (∫ x in 0..L, allowance B C G L x) - (∫ x in 0..L, B.energy x) =
      ∫ x in 0..L, shearAllowance B C G L x := by
  have u := uIcc_of_le len
  rw [← intervalIntegral.integral_sub
    (cost.intervalIntegrable_of_Icc len) (energy.intervalIntegrable_of_Icc len)]
  apply intervalIntegral.integral_congr
  rw [u]
  exact fun x hx => allowance_excess hG rev x hx

theorem directional_width (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples B)
    (pair : Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (B y) (2*R) ∧ ProfileTest (C y) (2*R))
    (optics : ∀ y, (B y).withRate.Conditions G ℏ (2*R) ∧
      (C y).withRate.Conditions G ℏ (2*R))
    (rev : ∀ y, ∀ x ∈ Icc 0 (2*R), (C y).energy x = (B y).energy (2*R-x)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (netEnergy D +
        ∫ y, (∫ x in 0..2*R, shearAllowance (B y) (C y) G (2*R) x) ∂Measure.count) / ℏ := by
  have eq (y : X) :=
    shear_correction hg D.length (rev y) (profiles y).1.energy
      (slab hg (profiles y).1 (profiles y).2 (optics y).1).continuous
  simpa only [eq] using width_with_flux hg hh obs pair profiles optics

theorem width_with_shear (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples B)
    (iso : D.Isolated) (rest : AtRest D.momentum)
    (pair : Paired Measure.count (fun y => (B y).withRate) (fun y => (C y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (B y) (2*R) ∧ ProfileTest (C y) (2*R))
    (optics : ∀ y, (B y).withRate.Conditions G ℏ (2*R) ∧
      (C y).withRate.Conditions G ℏ (2*R))
    (rev : ∀ y, ∀ x ∈ Icc 0 (2*R), (C y).energy x = (B y).energy (2*R-x)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (mass D.momentum +
        ∫ y, (∫ x in 0..2*R, shearAllowance (B y) (C y) G (2*R) x) ∂Measure.count) / ℏ := by
  rw [← netEnergy_rest iso rest]
  exact directional_width hg hh obs pair profiles optics rev

end
end Theory.SlabReadings
