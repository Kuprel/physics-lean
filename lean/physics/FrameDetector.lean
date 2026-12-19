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

end
end Theory.FrameDetector
