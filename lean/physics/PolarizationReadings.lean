import physics.Axioms
import math.PolarizationReadings
import physics.ExperimentalConditions
import physics.ChiralExperiments
import physics.FamilyReadings

namespace Theory
noncomputable section
open Filter Topology Charges ChargeTests PolarizationRates ProbeIntensities
  TransitionMeter RayEmission Gauge Axioms ExperimentalConditions

namespace PolarizationReadings

/-- Comparing one click, even just on a subsequence, kills the
limiting net charge. No comparison of the original shifted arrays
or of the phases of the detector responses is used. -/
theorem net_zero {w : ℕ → ℂ} {ω : ℕ → ℝ} {r : ℕ → Bool → ℂ} {z : ℂ} {C : ℝ}
    (hw : Tendsto w atTop (𝓝 z)) (hω : Tendsto ω atTop (𝓝[>] 0))
    (hr : ∀ k b, ‖r k b‖ ≤ C)
    (sameRun : ∀ k, A22 (protocol (w k) (ω k) (r k))) : z = 0 := by
  have eq : click (z * ((1 : ℝ) : ℂ)) = click (z * ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((TransitionMeter.continuous.tendsto _).comp
        (pulse_limit hw hω (fun k => hr k true) 1))
      ((TransitionMeter.continuous.tendsto _).comp
        (pulse_limit hw hω (fun k => hr k false) 0)) ?_
    exact (Eventually.of_forall fun k => sameRun k true false () ()).frequently
  have sq := (TransitionMeter.same _ _).mp eq
  simpa using sq

/-- Only a sequence of joint runs is required. No relation is imposed
between the rate of growth and the rate of decrease of frequency. -/
def PickupTest (A : ArrayProbe) (l : List Kind) (u : ℝ) : Prop :=
  ∃ (size : ℕ → ℕ) (ω : ℕ → ℝ) (r : ℕ → Bool → ℂ) (C : ℝ),
    Tendsto size atTop atTop ∧ Tendsto ω atTop (𝓝[>] 0) ∧
    (∀ k, 0 < ω k) ∧ (∀ k b, ‖r k b‖ ≤ C) ∧
    ∀ k, A22 (protocol (net A l u (size k)) (ω k) (r k))

/-- The profile normalization gives a full limit. A single sequence
of calibrated comparisons suffices to identify its value. -/
theorem flat_of_pickup {A : ArrayProbe} {l : List Kind} {u : ℝ} (h : PickupTest A l u) :
    flat A l u := by
  obtain ⟨size,ω,r,C,hs,hω,_,hr,eq⟩ := h
  have zero := net_zero ((PolarizationRates.limit A l u).comp hs) hω hr eq
  exact (flat_iff A l u).mpr (Complex.ofReal_eq_zero.mp zero)

theorem shifts {A : ArrayProbe} {l : List Kind} {u : ℝ}
    (h : PickupTest A l u) (gap : Headroom A l u) : unchanged A l u :=
  individual A l u ((headroom_iff A l u).mp gap) (flat_of_pickup h)

/-- Both polarization tests on the original arrays. Each conclusion
covers both signs and the full size sequence. -/
theorem polarization_intensities {A B : ArrayProbe} {l : List Kind}
    (ha : PickupTest A l 0) (hb : PickupTest B l 1)
    (ga : Headroom A l 0) (gb : Headroom B l 1) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  ⟨shifts ha ga, shifts hb gb⟩

/-- Use actual copies of the measured list, with no assumption on
multiplet ordering, the numerical charges or the anomaly sums. -/
theorem cancellation {l : List Kind} (h : FamilyScan l)
    (A B : ArrayProbe) {m : ℕ} (hm : 0 < m)
    (ha : PickupTest A (copies m l) 0) (hb : PickupTest B (copies m l) 1)
    (ga : Headroom A (copies m l) 0) (gb : Headroom B (copies m l) 1) :
    Consistent l := by
  obtain ⟨left,right⟩ := polarization_intensities ha hb ga gb
  exact FamilyReadings.measured_cancellation h A B hm left right

theorem measured_charges {l : List Kind} (h : FamilyScan l)
    (A B : ArrayProbe) {m : ℕ} (hm : 0 < m)
    (ha : PickupTest A (copies m l) 0) (hb : PickupTest B (copies m l) 1)
    (ga : Headroom A (copies m l) 0) (gb : Headroom B (copies m l) 1) :
    l.Perm (family (2/3) (-1)) :=
  FamilyReadings.quantization h (cancellation h A B hm ha hb ga gb)

/-- A closed array supplies a concrete compatible subsequence. This is
an existence check, independent of the proof from detector readings. -/
theorem pickup_of_flux {l : List Kind} {u : ℝ} (A : ArrayProbe)
    (h : FluxPump.admits l 0 u) : PickupTest A l u := by
  have step (k : ℕ) : ∃ n ≥ k, net A l u n = 0 := by
    obtain ⟨n,hn,m,P,E,he⟩ := frequently_atTop.mp h k
    refine ⟨n,hn,?_⟩
    rw [net_eq, ← FluxPump.net P, ← funext he, FluxPump.closed, zero_div, Complex.ofReal_zero]
  choose size hs he using step
  let ω : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) : 0 < ω k := by unfold ω; positivity
  refine ⟨size, ω, fun _ _ => 0, 0, tendsto_atTop_mono hs tendsto_id, ?_, hp, by simp, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hp⟩
  · intro k b c _ _
    simp [protocol, pulse_linear, he]

/-- The measured family alone does not imply the two intensity limits.
The scan accepts these charges while cancellation excludes them. -/
theorem scan_insufficient (A B : ArrayProbe) {m : ℕ} (hm : 0 < m) :
    FamilyScan (family 1 (-2)) ∧
    ¬ (unchanged A (copies m (family 1 (-2))) 0 ∧
      unchanged B (copies m (family 1 (-2))) 1) := by
  refine ⟨FamilyReadings.family_test _ _, ?_⟩
  rintro ⟨ha,hb⟩
  have he := (PolarizationRates.charges A B hm ha hb).2.1
  norm_num at he

/-- A compatible crossing-current detector supplies the comparisons
for the pickup. Its individual cell paths need not agree with those
of the ordinary array. -/
theorem pickup_of_detector {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} {D : Meter O} {l : List Kind} {u : ℝ}
    (A : ArrayProbe) (h : FrameDetector.probe D l u) : PickupTest A l u :=
  pickup_of_flux A ((FrameDetector.gauss D l u).mp h)

/-- The gauge sums can already be inferred from the two pickups.
The reference bound is only used to recover the two individual
intensity differences, which contain an extra interference term. -/
theorem pickup_charges (A B : ArrayProbe) {m : ℕ} (hm : 0 < m) (q e : ℝ)
    (ha : PickupTest A (copies m (family q e)) 0)
    (hb : PickupTest B (copies m (family q e)) 1) : q = 2/3 ∧ e = -1 :=
  (charges_forced q e).mp ((PolarizationRates.family_iff A B hm q e).mp
    ⟨flat_of_pickup ha, flat_of_pickup hb⟩)

/-- At the standard charges compatible arrays exist on arbitrarily
large areas. The normalized net is independent of the chosen profile. -/
theorem pickup_iff (A B : ArrayProbe) {m : ℕ} (hm : 0 < m) (q e : ℝ) :
    PickupTest A (copies m (family q e)) 0 ∧ PickupTest B (copies m (family q e)) 1 ↔
    q = 2/3 ∧ e = -1 := by
  constructor
  · rintro ⟨ha,hb⟩
    exact pickup_charges A B hm q e ha hb
  · rintro ⟨rfl,rfl⟩
    exact ⟨pickup_of_flux A (FluxPump.realizable m _ (.inl rfl)),
      pickup_of_flux B (FluxPump.realizable m _ (.inr rfl))⟩

section Calibration
open ChiralMeasure (area band)
open FluxPump (population transfer)

variable (A : ArrayProbe)

variable {A} {f g : ∀ n, Fin (A.size n + 1) → ℝ}

variable (A)

/-- The existing closed-flux input suffices at fixed calibration, with
no separate bound or polarization comparison. -/
theorem of_closed_flux {A : ArrayProbe} {l : List Kind} {u : ℝ}
    (h : Calibrated A) (flux : FluxPump.admits l 0 u) : unchanged A l u :=
  shifts (pickup_of_flux A flux) (calibrated h l u)

theorem calibrated_intensities {A B : ArrayProbe} {l : List Kind}
    (ha : PickupTest A l 0) (hb : PickupTest B l 1)
    (ga : Calibrated A) (gb : Calibrated B) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  polarization_intensities ha hb (calibrated ga l 0) (calibrated gb l 1)

/-- Both conclusions also follow from the two existing closed-flux
tests, with no separate bounds on the unshifted intensities. -/
theorem both_of_closed_flux {A B : ArrayProbe} {l : List Kind}
    (ha : FluxPump.admits l 0 0) (hb : FluxPump.admits l 0 1)
    (ga : Calibrated A) (gb : Calibrated B) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  ⟨of_closed_flux ga ha, of_closed_flux gb hb⟩

theorem both_of_detectors {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} {D : Meter O} {A B : ArrayProbe} {l : List Kind}
    (ha : FrameDetector.probe D l 0) (hb : FrameDetector.probe D l 1)
    (ga : Calibrated A) (gb : Calibrated B) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  calibrated_intensities (pickup_of_detector A ha) (pickup_of_detector B hb) ga gb

/-- Substitute both derived intensity limits into the charge proof on
the original measured list. This route uses the two closed-flux tests. -/
theorem cancellation_of_flux {l : List Kind} (h : FamilyScan l)
    (A B : ArrayProbe) {m : ℕ} (hm : 0 < m)
    (ha : FluxPump.admits (copies m l) 0 0) (hb : FluxPump.admits (copies m l) 0 1)
    (ga : Calibrated A) (gb : Calibrated B) : Consistent l := by
  obtain ⟨left,right⟩ := both_of_closed_flux ha hb ga gb
  exact FamilyReadings.measured_cancellation h A B hm left right
end Calibration

/-- An explicit joint example with a common offset independent of
size. Neither detector has to be dark. -/
theorem examples (x y : ℂ) (m : ℕ) :
    let l := copies m (family (2/3) (-1))
    let A := oneCell (fun _ => x)
    let B := oneCell (fun _ => y)
    (PickupTest A l 0 ∧ Headroom A l 0) ∧ (PickupTest B l 1 ∧ Headroom B l 1) := by
  have gap (z : ℂ) (l : List Kind) (u : ℝ) : Headroom (oneCell (fun _ => z)) l u := by
    apply (headroom_iff _ _ _).mpr
    exact ⟨‖z‖^2, fun n => by rw [shift, zero_mul, add_zero, reference]⟩
  exact ⟨⟨pickup_of_flux _ (FluxPump.realizable m _ (.inl rfl)), gap _ _ _⟩,
    ⟨pickup_of_flux _ (FluxPump.realizable m _ (.inr rfl)), gap _ _ _⟩⟩

open ChiralMeasure (area band)

/-- A common, growing offset can defeat the individual test even
with the standard charges, normalized profiles and fixed geometry. -/
theorem saturation_counterexample :
    PickupTest growing (family (2/3) (-1)) 0 ∧
    ¬ unchanged growing (family (2/3) (-1)) 0 := by
  constructor
  · apply pickup_of_flux
    simpa [copies] using FluxPump.realizable 1 0 (.inl rfl)
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((h 1 (Or.inl rfl)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 2)))
    have small := hN (6*N+2) (by omega)
    simp only [shift, one_mul, zero_mul, add_zero] at small
    change ‖baseline growing _ _ _ + net growing _ _ _‖^2 - ‖baseline growing _ _ _‖^2 < 2 at small
    rw [residual, growing, reference] at small
    exact (not_le.mpr small) (MatterCalibration.offset _ (by unfold area; positivity))
end PolarizationReadings
end
end Theory
