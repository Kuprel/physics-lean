import FromAxioms.FrameDetector
import FromAxioms.ProbeIntensities

/-!
# A neutral pair with two independent compositions

The static experiment already has two charge measurements. Suppose a
body contains Z proton-electron pairs and N neutrons, with additive
electric charge. The two measurements determine the charges of a
minimal family if the two compositions are linearly independent.
Neither the composition nor its relation to particle charges is
specified by the acceleration axioms.
-/
namespace FromAxioms.ChiralExperiments
noncomputable section
open Charges ChargeTests SourceNode AnomalyTraces ChiralRegulator
  ModelOperations TransitionMeter

variable {P S : Type*} (T : StaticTest P S)

/-- The calibration uses particle counts, without any anomaly,
regulator or detector hypothesis. -/
def composition (q e : ℝ) (Z N : ℕ) := Z * hydrogen q e + N * neutron q

def samples (q e : ℝ) (Z N Z' N' : ℕ) : Prop :=
  T.sourceCharge T.pair = composition q e Z N ∧
  T.probeCharge T.pair = composition q e Z' N'

theorem charges {q e : ℝ} {Z N Z' N' : ℕ}
    (independent : Z * N' ≠ Z' * N) (cal : samples T q e Z N Z' N') :
    q = 2/3 ∧ e = -1 := by
  have det : (Z:ℝ) * N' - Z' * N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast independent)
  have h := cal.1.symm.trans T.neutral.1
  have k := cal.2.symm.trans T.neutral.2
  unfold composition at h k
  have a : hydrogen q e = 0 := by
    apply (mul_eq_zero.mp (show ((Z:ℝ) * N' - Z' * N) * hydrogen q e = 0 from ?_)).resolve_left det
    linear_combination (N':ℝ) * h - (N:ℝ) * k
  have b : neutron q = 0 := by
    apply (mul_eq_zero.mp (show ((Z:ℝ) * N' - Z' * N) * neutron q = 0 from ?_)).resolve_left det
    linear_combination (Z:ℝ) * k - (Z':ℝ) * h
  unfold hydrogen proton down at a
  unfold neutron down at b
  constructor <;> linarith

variable (R : ChiralMeasure.Regulator) (B C : Background)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

/-- Repeating an identical multiplet any positive number of times
preserves and reflects cancellation, including the colour anomaly. -/
theorem cancel_copies {m : ℕ} (hm : 0 < m) (l : List Kind) :
    Cancel (copies m l) ↔ Cancel l := by
  simp only [Cancel,anomaly,copies,List.map_flatten,List.map_replicate,
    List.sum_flatten,List.sum_replicate,nsmul_eq_mul,mul_eq_zero,
    (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne',false_or]

theorem measure_iff (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    {m : ℕ} (hm : 0 < m) (q e : ℝ) :
    ChiralMeasure.consistent R B C (copies m (family q e)) ↔ q = 2/3 ∧ e = -1 := by
  rw [ChiralMeasure.criterion R B C _ (copies_allowed (allowed q e) m) hi,
    cancel_copies hm,family_cancel]


def flux (l : List Kind) : Prop := FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1
def detectors (l : List Kind) : Prop := FrameDetector.probe D l 0 ∧ FrameDetector.probe D l 1

/-- For the calibrated family every regulator and every pair of
backgrounds works, even when the indices happen to agree. -/
theorem experiments {q e : ℝ} {Z N Z' N' : ℕ} (m : ℕ)
    (independent : Z * N' ≠ Z' * N) (cal : samples T q e Z N Z' N') :
    ChiralMeasure.consistent R B C (copies m (family q e)) ∧
    flux (copies m (family q e)) ∧ detectors D (copies m (family q e)) := by
  obtain ⟨rfl,rfl⟩ := charges T independent cal
  have cancel : Cancel (copies m (family (2/3) (-1))) := by
    intro a b u t r
    rw [anomaly,copies,List.map_flatten,List.map_replicate,List.sum_flatten,
      List.map_replicate,List.sum_replicate,
      show ((family (2/3) (-1)).map _).sum = (0:ℝ) from
        (family_cancel _ _).mpr ⟨rfl,rfl⟩ a b u t r,smul_zero]
  have left := FluxPump.realizable m 0 (.inl rfl)
  have right := FluxPump.realizable m 1 (.inr rfl)
  refine ⟨?_,⟨left,right⟩,(FrameDetector.gauss D _ _).mpr left,
    (FrameDetector.gauss D _ _).mpr right⟩
  intro a b u t
  rw [ChiralMeasure.invariant_iff,ChiralMeasure.invariant_iff]
  exact ⟨cancel _ _ _ _ _,cancel _ _ _ _ _⟩

/-- Two samples of pure hydrogen can have exactly the same static
readings with all three experimental requirements violated. -/
theorem dependent (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    {m : ℕ} (hm : 0 < m) :
    PhotonSource.physics 1 ∧ samples PhotonSource.pair 1 (-2) 1 0 2 0 ∧
    ¬ChiralMeasure.consistent R B C (copies m (family 1 (-2))) ∧
    ¬flux (copies m (family 1 (-2))) ∧ ¬detectors D (copies m (family 1 (-2))) := by
  refine ⟨(PhotonSource.family one_pos.le).1,?_,?_,?_,?_⟩
  · norm_num [samples,composition,PhotonSource.pair,hydrogen,proton,down]
  · rw [measure_iff R B C hi hm]
    norm_num
  · rw [flux,FluxPump.family_iff hm]
    norm_num
  · rw [detectors,FrameDetector.family_test D hm]
    norm_num


open PolarizationRates ProbeIntensities

theorem intensities {q e : ℝ} {Z N Z' N' : ℕ} {m : ℕ}
    (independent : Z * N' ≠ Z' * N) (cal : samples T q e Z N Z' N')
    (hm : 0 < m) (X Y : ArrayProbe)
    (x : Bounded X (copies m (family q e)) 0)
    (y : Bounded Y (copies m (family q e)) 1) :
    unchanged X (copies m (family q e)) 0 ∧ unchanged Y (copies m (family q e)) 1 :=
  (both_iff X Y hm q e x y).mpr (charges T independent cal)

section Reconstruction
open QuantumConsequences QubitFromModel QuantumTheory
variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {A : Set V} {M : Model ρ A F H} {ops : Family F}

/-- One reconstructed detector suffices for every calibrated sample and
every positive number of copies. -/
theorem reconstructed (rules : Rules M ops) :
    ∃ D : Meter (ops 2), ∀ q e : ℝ, ∀ Z N Z' N' : ℕ,
      Z * N' ≠ Z' * N → samples T q e Z N Z' N' →
      ∀ m : ℕ, 0 < m → detectors D (copies m (family q e)) := by
  obtain ⟨E,_,probe⟩ := FrameDetector.from_laboratories rules
  exact ⟨E, fun q e _ _ _ _ independent cal m hm =>
    (probe m hm q e).mpr ((charges_forced q e).mpr (charges T independent cal))⟩

end Reconstruction
end
end FromAxioms.ChiralExperiments
