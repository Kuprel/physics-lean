import FromAxioms.PolarizationReadings
import FromAxioms.HiggsTerms

/-!
# The two magnetic-torus experiments of A19

Each size and frequency request is finite. The pickup carries the
normalized sum of the crossing charges, whereas the ordinary detector
sees the individual cell trajectories. Only the pickup is compared
between frames. No shifted intensity is a premise of the experiment.
-/

namespace FromAxioms
noncomputable section
open Filter Topology Charges ChargeTests PolarizationRates PolarizationReadings
  SourceNode

namespace TorusReadings

/-- Ask for a run beyond a prescribed size and below a prescribed
positive frequency. The two frames see one binary event, and the
background can differ between frames and between requests. -/
def trials (A : ArrayProbe) (l : List Kind) (u : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (ω : ℝ) (r : Bool → ℂ), N ≤ n ∧ 0 < ω ∧ ω < ε ∧
      (∀ b, ‖r b‖ ≤ C) ∧ A19 (protocol (net A l u n) ω r)

end TorusReadings
open TorusReadings

/-- A19 on the two actual arrays testing the same matter. The reference
click stays a fixed positive distance below saturation on each array.
The two arrays need not have the same gains, offsets or cell profiles. -/
structure SourceNode.A19.polarization (A B : ArrayProbe) (l : List Kind) : Prop where
  first : trials A l 0
  second : trials B l 1
  referenceA : Headroom A l 0
  referenceB : Headroom B l 1

namespace TorusReadings

variable {A B : ArrayProbe} {l : List Kind} {u : ℝ}

/-- Finite requests and a sequence of successful runs are equivalent.
No uniform limit in the size or the frequency is assumed. -/
theorem trials_iff : trials A l u ↔ PickupTest A l u := by
  constructor
  · rintro ⟨C,h⟩
    choose size ω r hs hp small hr eq using
      fun k => h k (1 / ((k : ℝ) + 1)) (by positivity)
    have freq : Tendsto ω atTop (𝓝 0) :=
      squeeze_zero (fun k => (hp k).le) (fun k => (small k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨size, ω, r, C, tendsto_atTop_mono hs tendsto_id,
      tendsto_nhdsWithin_iff.mpr ⟨freq, Eventually.of_forall hp⟩, hp, hr, eq⟩
  · rintro ⟨size,ω,r,C,hs,hω,hp,hr,eq⟩
    refine ⟨C, fun N ε hε => ?_⟩
    have large := hs.eventually (eventually_ge_atTop N)
    have small := (hω.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
    obtain ⟨k,hk,hsmall⟩ := (large.and small).exists
    exact ⟨size k, ω k, r k, hk, hp k, hsmall, hr k, eq k⟩

/-- With bounded geometric gain and common offset, profile normalization
supplies both reference bounds. Only the pickup runs are needed. -/
theorem calibrated_test (ha : trials A l 0) (hb : trials B l 1)
    (ga : Calibrated A) (gb : Calibrated B) : A19.polarization A B l :=
  ⟨ha, hb, calibrated ga l 0, calibrated gb l 1⟩

/-- Both signs on both ordinary detectors, along the full size sequence. -/
theorem polarization_intensities (h : A19.polarization A B l) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  PolarizationReadings.polarization_intensities
    (trials_iff.mp h.first) (trials_iff.mp h.second) h.referenceA h.referenceB

/-- Apply the two limits to copies of the original unordered sample. -/
theorem cancellation (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) : Consistent l := by
  obtain ⟨ha,hb⟩ := polarization_intensities h
  exact FamilyReadings.measured_cancellation familyScan A B hm ha hb

/-- The same four sums determine the representation and charge list. -/
theorem measured_charges (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) : l.Perm (family (2/3) (-1)) :=
  FamilyReadings.quantization familyScan (cancellation familyScan hm h)

/-- The experiment admits actual mathematical models at every positive
copy count, with independently chosen constant background amplitudes. -/
theorem examples (x y : ℂ) (m : ℕ) :
    A19.familyTest (family (2/3) (-1)) ∧
    A19.polarization (oneCell (fun _ => x)) (oneCell (fun _ => y))
      (copies m (family (2/3) (-1))) := by
  obtain ⟨⟨a,ga⟩,⟨b,gb⟩⟩ := PolarizationReadings.examples x y m
  exact ⟨FamilyReadings.family_test _ _, trials_iff.mpr a, trials_iff.mpr b, ga, gb⟩

/-- The pickup tests alone do not protect the individual intensity
limits against an arbitrarily growing common offset. -/
theorem reference_needed :
    trials growing (family (2/3) (-1)) 0 ∧
    trials (oneCell (fun _ => 0)) (family (2/3) (-1)) 1 ∧
    ¬ unchanged growing (family (2/3) (-1)) 0 := by
  obtain ⟨ha,fail⟩ := saturation_counterexample
  have hb := (examples 0 0 1).2.second
  exact ⟨trials_iff.mpr ha, by simpa [copies] using hb, fail⟩

/-- For copies of the measured family, the two-frame experiment implies
invariance in any two regulator backgrounds. General multiplets are a
separate problem. -/
theorem measure (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) (k : ℕ) (R : ChiralMeasure.Regulator)
    (U V : ChiralRegulator.Background) :
    ChiralMeasure.consistent R U V (copies k l) := by
  have ht := (FamilyReadings.traces familyScan).mpr (cancellation familyScan hm h)
  have repeated : AnomalyTraces.Cancel (copies k l) := by
    intro a b u t r
    rw [AnomalyTraces.anomaly, copies, List.map_flatten, List.map_replicate,
      List.sum_flatten, List.map_replicate, List.sum_replicate]
    exact (congrArg (fun x : ℝ => k • x) (ht a b u t r)).trans (smul_zero k)
  intro a b u t
  rw [ChiralMeasure.invariant_iff, ChiralMeasure.invariant_iff]
  exact ⟨repeated _ _ _ _ _, repeated _ _ _ _ _⟩

/-- Compatibility is a property of the total charge. The normalized
profiles may subsequently be chosen independently at every size. -/
def compatible (l : List Kind) (u : ℝ) (n : ℕ) : Prop :=
  (l.map fun j => AnomalyTraces.weights j
    (ChiralMeasure.density MeasureWard.flat n) 0 0 u 1).sum = 0

theorem compatible_sizes (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) (k : ℕ) (hu : u = 0 ∨ u = 1) :
    ∃ᶠ n in atTop, compatible (copies k l) u n := by
  have p := measured_charges familyScan hm h
  have perm : (copies k l).Perm (copies k (family (2/3) (-1))) := by
    unfold copies
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      exact p.append ih
  apply (FluxPump.realizable k u hu).mono
  rintro n ⟨z,P,E,he⟩
  unfold compatible
  rw [(perm.map _).sum_eq, ← FluxPump.net P, ← funext he, FluxPump.closed, zero_div]

/-- At a compatible size construct a flux for the actual profiles,
with the correct divergence at every cell. -/
theorem route {n : ℕ} (hc : compatible l u n) {z : ℕ}
    (P : FluxPump.Profile (Fin (z+1))) :
    ∃ E : Fin (z+1) → Fin (z+1) → ℝ,
      ∀ i, FluxPump.divergence E i = FluxPump.matter P l n 0 u i :=
  FluxPump.route P 0 l n 0 u hc

theorem flux_balance (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) (k : ℕ) :
    FluxPump.admits (copies k l) 0 0 ∧ FluxPump.admits (copies k l) 0 1 := by
  constructor
  · exact (compatible_sizes familyScan hm h k (Or.inl rfl)).mono
      fun n hn => ⟨A.size n, A.profile n, route hn (A.profile n)⟩
  · exact (compatible_sizes familyScan hm h k (Or.inr rfl)).mono
      fun n hn => ⟨B.size n, B.profile n, route hn (B.profile n)⟩

section Detector
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  {O : ModelOperations.Operations W} (D : TransitionMeter.Meter O)

/-- A separate outgoing line carries each cell's unnormalized transfer.
The parallel beam has a regular background and the same click probability
in every allowed frame at every positive frequency. -/
theorem cell_sources {n : ℕ} (hc : compatible l u n) {z : ℕ}
    (P : FluxPump.Profile (Fin (z+1))) :
    FrameDetector.sameRun D (FrameDetector.parallel (Fin (z+1)))
      (fun i => (FluxPump.matter P l n 0 u i : ℂ)) := by
  obtain ⟨E,he⟩ := route hc P
  rw [FrameDetector.parallel_iff, ← Complex.ofReal_sum, ← funext he, FluxPump.closed,
    Complex.ofReal_zero]

theorem detector_sources (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) (k : ℕ) :
    FrameDetector.probe D (copies k l) 0 ∧ FrameDetector.probe D (copies k l) 1 := by
  constructor
  · exact (compatible_sizes familyScan hm h k (Or.inl rfl)).mono fun n hn =>
      ⟨A.size n, A.profile n, FrameDetector.parallel _, cell_sources D hn (A.profile n)⟩
  · exact (compatible_sizes familyScan hm h k (Or.inr rfl)).mono fun n hn =>
      ⟨B.size n, B.profile n, FrameDetector.parallel _, cell_sources D hn (B.profile n)⟩

end Detector

/-- The reconstructed charges select all three Yukawa terms. The
interactions still have free coefficients. The corresponding bare
terms would carry nonzero charge. -/
theorem neutral_yukawa (familyScan : A19.familyTest l) {m : ℕ} (hm : 0 < m)
    (h : A19.polarization A B (copies m l)) :
    ∃ q e : ℝ, l.Perm (family q e) ∧
      ∀ (L : HiggsTerms.Doublet) (R : HiggsTerms.Singlet),
        -HiggsTerms.left q e L + HiggsTerms.right q e R ≠ 0 ∧
        ∀ H : HiggsTerms.Scalar,
          -HiggsTerms.left q e L + HiggsTerms.charge H + HiggsTerms.right q e R = 0 ↔
          (L = .quark ∧ R = .up ∧ H = .conjugate) ∨
          (L = .quark ∧ R = .down ∧ H = .direct) ∨
          (L = .lepton ∧ R = .electron ∧ H = .direct) := by
  refine ⟨2/3, -1, measured_charges familyScan hm h, ?_⟩
  have hc := (AnomalyTraces.family_cancel (2/3) (-1)).mpr ⟨rfl,rfl⟩
  exact fun L R => ⟨HiggsTerms.bare_mass_forbidden hc L R, HiggsTerms.yukawa hc L R⟩

end TorusReadings
end
end FromAxioms
