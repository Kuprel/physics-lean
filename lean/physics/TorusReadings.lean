import physics.Axioms
import math.TorusReadings
import physics.ExperimentalConditions
import physics.PolarizationReadings

namespace Theory
noncomputable section
open Filter Topology Charges ChargeTests PolarizationRates PolarizationReadings
  Axioms ExperimentalConditions

open TorusReadings

namespace TorusReadings

variable {A B : ArrayProbe} {l : List Kind} {u : ℝ}

/-- Ask for a run beyond a prescribed size and below a prescribed
positive frequency. The two frames see one binary event, and the
background can differ between frames and between requests. -/
def trials (A : ArrayProbe) (l : List Kind) (u : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (ω : ℝ) (r : Bool → ℂ), N ≤ n ∧ 0 < ω ∧ ω < ε ∧
      (∀ b, ‖r b‖ ≤ C) ∧ A20 (protocol (net A l u n) ω r)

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

/-- Frame agreement with adjustable bounded backgrounds is equivalent
to a vanishing contrast. The converse constructs backgrounds and does
not assert that a given apparatus is able to realize them. -/
theorem trials_flat : trials A l u ↔ flat A l u := by
  refine ⟨fun h => flat_of_pickup (trials_iff.mp h),fun h => ⟨1,?_⟩⟩
  intro N ε hε
  obtain ⟨n,ω,r,hn,hp,hs,hr,zero⟩ := cancel_pulses h N ε hε
  refine ⟨n,ω,r,hn,hp,hs,hr,?_⟩
  intro b c _ _
  simp only [protocol,zero]

theorem paired_iff : Paired A B l ↔
    trials A l 0 ∧ trials B l 1 ∧ Headroom A l 0 ∧ Headroom B l 1 :=
  ⟨fun h => ⟨trials_flat.mpr h.first, trials_flat.mpr h.second, h.referenceA, h.referenceB⟩,
   fun ⟨a,b,c,d⟩ => ⟨trials_flat.mp a, trials_flat.mp b, c, d⟩⟩

/-- With bounded geometric gain and common offset, profile normalization
supplies both reference bounds. Only the pickup runs are needed. -/
theorem calibrated_test (ha : trials A l 0) (hb : trials B l 1)
    (ga : Calibrated A) (gb : Calibrated B) : Paired A B l :=
  ⟨trials_flat.mp ha, trials_flat.mp hb, calibrated ga l 0, calibrated gb l 1⟩

/-- Apply the two limits to copies of the original unordered sample. -/
theorem cancellation (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) : Consistent l := by
  obtain ⟨ha,hb⟩ := TorusReadings.polarization_intensities h
  exact FamilyReadings.measured_cancellation familyScan A B hm ha hb

/-- The same four sums determine the representation and charge list. -/
theorem measured_charges (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) : l.Perm (family (2/3) (-1)) :=
  FamilyReadings.quantization familyScan (cancellation familyScan hm h)

/-- The experiment admits actual mathematical models at every positive
copy count, with independently chosen constant background amplitudes. -/
theorem examples (x y : ℂ) (m : ℕ) :
    FamilyScan (family (2/3) (-1)) ∧
    Paired (oneCell (fun _ => x)) (oneCell (fun _ => y))
      (copies m (family (2/3) (-1))) := by
  obtain ⟨⟨a,ga⟩,⟨b,gb⟩⟩ := PolarizationReadings.examples x y m
  exact ⟨FamilyReadings.family_test _ _, flat_of_pickup a, flat_of_pickup b, ga, gb⟩

/-- The pickup tests alone do not protect the individual intensity
limits against an arbitrarily growing common offset. -/
theorem reference_needed :
    trials growing (family (2/3) (-1)) 0 ∧
    trials (oneCell (fun _ => 0)) (family (2/3) (-1)) 1 ∧
    ¬ unchanged growing (family (2/3) (-1)) 0 := by
  obtain ⟨ha,fail⟩ := saturation_counterexample
  have hb := trials_flat.mpr (examples 0 0 1).2.second
  exact ⟨trials_iff.mpr ha, by simpa [copies] using hb, fail⟩

/-- For copies of the measured family, the two-frame experiment implies
invariance in any two regulator backgrounds. General multiplets are a
separate problem. -/
theorem measure (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) (k : ℕ) (R : ChiralMeasure.Regulator)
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

theorem compatible_sizes (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) (k : ℕ) (hu : u = 0 ∨ u = 1) :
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

theorem flux_balance (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) (k : ℕ) :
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
    A20 (FrameDetector.protocol D (FrameDetector.parallel (Fin (z+1)))
      (fun i => (FluxPump.matter P l n 0 u i : ℂ))) := by
  obtain ⟨E,he⟩ := route hc P
  rw [FrameDetector.parallel_iff, ← Complex.ofReal_sum, ← funext he, FluxPump.closed,
    Complex.ofReal_zero]

theorem detector_sources (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) (k : ℕ) :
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
theorem neutral_yukawa (familyScan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (h : Paired A B (copies m l)) :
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
end Theory
