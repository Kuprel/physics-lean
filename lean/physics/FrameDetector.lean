import math.FrameDetector
import physics.TransitionMeter

namespace Theory.FrameDetector
open Filter Topology TransitionMeter RayEmission Gauge ModelOperations
open HigherSpin (soft mink)
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)
    {ι : Type} [Fintype ι] (B : Beam ι) (w : ι → ℂ)

theorem sameRun_iff : Axioms.A20 (protocol D B w) ↔ ∀ L, observer L → ∀ ω : ℝ, 0 < ω →
    odds D B w L ω = odds D B w 1 ω := by
  constructor
  · exact fun h L hL ω hω => h ⟨L,Or.inl hL⟩ ⟨1,Or.inr rfl⟩ ⟨ω,hω⟩ ()
  · intro h i j ω _
    have aux (L : {L : Frame // observer L ∨ L = 1}) :
        odds D B w L.val ω.val = odds D B w 1 ω.val := by
      rcases L.property with hL|hL
      · exact h _ hL _ ω.property
      · rw [hL]
    exact (aux i).trans (aux j).symm

theorem noGain (s1 : Axioms.A20 (protocol D B w)) (c : ℂ) : NoGain D B w c := by
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact ((sameRun_iff D B w).mp s1 _ (allowed c.re c.im) ω hω).le

theorem conservation (s1 : Axioms.A20 (protocol D B w)) : ∑ i, w i = 0 :=
  conservation_of_two D B w (noGain D B w s1 _) (noGain D B w s1 _)

theorem intensities (s1 : Axioms.A20 (protocol D B w)) (c : ℂ) :
    ‖soft 1 w B.p qC (pol + c • qC)‖^2 = ‖soft 1 w B.p qC pol‖^2 :=
  intensity_eq_of_sum B w (conservation D B w s1) c

theorem parallel_iff : Axioms.A20 (protocol D (parallel ι) w) ↔ ∑ i, w i = 0 :=
  ⟨conservation D _ _,fun h => (sameRun_iff D _ _).mpr fun L _ ω _ => parallel_odds D w h L ω⟩

/-- Availability of a family of preparations in a laboratory does
not make its labels different observers' descriptions of one run. -/
theorem single : ¬Axioms.A20 (protocol D (parallel Unit) (fun _ => 1)) := by
  simp [parallel_iff]

open Charges ChargeTests ChiralMeasure

/-- The charge transferred in each cell is carried by one outgoing line. Arrays
and backgrounds need not agree between the two probes or volumes. -/
def probe (l : List Kind) (u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : FluxPump.Profile (Fin (m+1))) (A : Beam (Fin (m+1))),
    Axioms.A20 (protocol D A (fun i => (FluxPump.matter P l n 0 u i : ℂ)))

theorem probe.twoShifts {l : List Kind} {u : ℝ} (h : probe D l u) : twoShifts D l u := by
  apply h.mono
  rintro n ⟨m,P,A,hA⟩
  exact ⟨m,P,A,noGain D A _ hA _,noGain D A _ hA _⟩

theorem gauss (l : List Kind) (u : ℝ) : probe D l u ↔ FluxPump.admits l 0 u := by
  refine ⟨fun h => (twoShifts_iff D l u).mp (probe.twoShifts D h),fun h => ?_⟩
  apply ((FluxPump.admits_iff_balanced l 0 u).mp h).mono
  rintro n ⟨m,P,hz⟩
  refine ⟨m,P,parallel _,(parallel_iff D _).mpr ?_⟩
  rw [← Complex.ofReal_sum,hz,Complex.ofReal_zero]

theorem family_test {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (probe D (copies m (family q r)) 0 ∧ probe D (copies m (family q r)) 1) ↔
      q = 2/3 ∧ r = -1 := by
  rw [gauss,gauss,FluxPump.family_iff hm q r]

theorem gauge_anomaly_cancellation {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (h₀ : probe D (copies m (family q r)) 0) (h₁ : probe D (copies m (family q r)) 1) :
    Consistent (family q r) :=
  (family_of_two_shifts D hm q r).mp ⟨probe.twoShifts D h₀,probe.twoShifts D h₁⟩

section Reconstruction
open QuantumConsequences QubitFromModel QuantumTheory
variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {S : Set V} {M : Model ρ S F H} {ops : Family F}

/-- The same detector works for every number of generations and all
charge assignments. Existence of the meter follows from the operational
reconstruction. The equivalence tests compatibility of the ray sources
with frame symmetry. It does not assert that nature realizes those sources. -/
theorem from_laboratories (rules : Rules M ops) :
    ∃ E : Meter (ops 2), (¬Axioms.A20 (protocol E (parallel Unit) (fun _ => 1))) ∧
      ∀ m : ℕ, 0 < m → ∀ q r : ℝ,
        (probe E (copies m (family q r)) 0 ∧ probe E (copies m (family q r)) 1) ↔
          Consistent (family q r) := by
  obtain ⟨E⟩ := exists_meter rules
  exact ⟨E,single E,fun _ hm q r => (family_test E hm q r).trans (charges_forced q r).symm⟩
end Reconstruction

/-- For a fixed meter and positive copy count, both comparisons together
characterize consistency within the two-parameter charge family. -/
theorem gauge_anomaly_iff {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (probe D (copies m (family q r)) 0 ∧ probe D (copies m (family q r)) 1) ↔
      Consistent (family q r) :=
  ⟨fun h => gauge_anomaly_cancellation D hm h.1 h.2,
    fun h => (family_test D hm q r).mpr ((charges_forced q r).mp h)⟩

/-- For every allowed matter list and positive copy count, the two
comparisons, at weak weights `u = 0` and `u = 1` with no colour background,
force the weak and cubic hypercharge sums to vanish. In the two-parameter
family the strong sum vanishes identically and these two sums force the
gravitational one. Outside the family the gravitational sum can stay
nonzero (`gravity_unseen`). -/
theorem anomaly_sums {m : ℕ} (hm : 0 < m) {l : List Kind} (hl : AnomalyTraces.Allowed l)
    (h₀ : probe D (copies m l) 0) (h₁ : probe D (copies m l) 1) :
    weakSum l = 0 ∧ cubicSum l = 0 :=
  sums_of_two_shifts D hm hl (probe.twoShifts D h₀) (probe.twoShifts D h₁)

/-- The comparisons need not see the gravitational sum. Eight colourless
left-handed weak singlets of hypercharge 1 balance one colourless
right-handed singlet of hypercharge 2 at every volume, so every probe
passes. The gravitational sum is 6, so `gauge_anomaly_cancellation`
cannot drop the two-parameter family. -/
theorem gravity_unseen :
    let l := List.replicate 8 (⟨1,1,1,1⟩ : Kind) ++ [⟨1,1,-1,2⟩]
    AnomalyTraces.Allowed l ∧ (∀ m u, probe D (copies m l) u) ∧ ¬ Consistent l := by
  intro l
  have cube (n : ℕ) (k : ℕ) : ChiralMeasure.density MeasureWard.flat n k = (k:ℝ)^3 := by
    have band : (ChiralMeasure.band n k : ℝ) = ChiralMeasure.area n * k := by
      have e : ChiralMeasure.area n * (k:ℝ) = (((n+1)*k : ℕ) : ℝ) := by
        change ((n:ℝ) + 1) * k = _
        push_cast
        ring
      rw [ChiralMeasure.band,abs_of_nonneg (Nat.cast_nonneg k),e,Nat.floor_natCast]
    have area : ChiralMeasure.area n ≠ 0 := by
      change (n:ℝ) + 1 ≠ 0
      positivity
    rw [ChiralMeasure.density,band,mul_div_cancel_left₀ _ area]
    simp only [MeasureWard.flat,ChiralRegulator.index]
    push_cast
    ring
  have balanced (n : ℕ) (u : ℝ) : (l.map fun k =>
      AnomalyTraces.weights k (ChiralMeasure.density MeasureWard.flat n) 0 0 u 1).sum = 0 := by
    have one := cube n 1
    have two := cube n 2
    push_cast at one two
    simp only [l,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,AnomalyTraces.weights]
    norm_num [one,two]
  refine ⟨?_,fun m u => (gauss D _ u).mpr ?_,?_⟩
  · intro k hk
    simp only [l,List.mem_append,List.mem_replicate,List.mem_singleton] at hk
    rcases hk with ⟨-,rfl⟩|rfl <;> simp
  · apply frequently_atTop.mpr
    intro r
    let Q : FluxPump.Profile (Fin 1) := ⟨fun _ _ _ _ _ => 1,by intros; exact zero_le_one,by simp⟩
    refine ⟨r,le_rfl,0,Q,FluxPump.route Q 0 _ _ _ _ ?_⟩
    rw [ChargeTests.copies,List.map_flatten,List.map_replicate,List.sum_flatten,
      List.map_replicate,List.sum_replicate,balanced r u,smul_zero]
  · rintro ⟨-,-,gravity,-⟩
    norm_num [l,gravitySum] at gravity

end
end Theory.FrameDetector
