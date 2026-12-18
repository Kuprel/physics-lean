import math.FrameDetector
import physics.TransitionMeter

namespace Theory.FrameDetector
open Filter Topology TransitionMeter RayEmission Gauge ModelOperations
open HigherSpin (soft mink)
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)
    {ι : Type} [Fintype ι] (B : Beam ι) (w : ι → ℂ)

theorem sameRun_iff : Axioms.A22 (protocol D B w) ↔ ∀ L, observer L → ∀ ω : ℝ, 0 < ω →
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

theorem intensities (s1 : Axioms.A22 (protocol D B w)) (c : ℂ) :
    ‖soft 1 w B.p qC (pol + c • qC)‖^2 = ‖soft 1 w B.p qC pol‖^2 := by
  have hl := factor B w c.re c.im
  rw [Complex.re_add_im] at hl
  apply (same _ _).mp
  refine tendsto_nhds_unique_of_frequently_eq
    ((TransitionMeter.continuous.tendsto _).comp hl)
    ((TransitionMeter.continuous.tendsto _).comp (rest B w)) ?_
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ω hω
  simpa only [odds,D.born,Function.comp_apply] using (sameRun_iff D B w).mp s1 _ (allowed c.re c.im) ω hω

theorem conservation (s1 : Axioms.A22 (protocol D B w)) : ∑ i, w i = 0 := by
  let G : RegulatedWard.Geometry ι := ⟨B.p,qC,pol,B.away⟩
  have diff := PolarizationRates.difference G w 0
  have same' (c : ℂ) : PolarizationRates.intensity G w 0 c =
      ‖soft 1 w B.p qC pol‖^2 := by
    simpa only [PolarizationRates.intensity,G,add_zero] using intensities D B w s1 c
  rw [PolarizationRates.contrast,same',same',same'] at diff
  have : ‖∑ i, w i‖^2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)

theorem parallel_iff : Axioms.A22 (protocol D (parallel ι) w) ↔ ∑ i, w i = 0 := by
  refine ⟨conservation D _ _,fun h => (sameRun_iff D _ _).mpr ?_⟩
  intro L _ ω _
  have he (K : Frame) : signal (parallel ι) w K ω = Complex.I * ω := by
    simp only [signal,line,parallel,← Finset.sum_mul,h,zero_mul,zero_add,mul_one]
  rw [odds,odds,he,he]

/-- Availability of a family of preparations in a laboratory does
not make its labels different observers' descriptions of one run. -/
theorem single : ¬Axioms.A22 (protocol D (parallel Unit) (fun _ => 1)) := by
  simp [parallel_iff]

open Charges ChargeTests ChiralMeasure

/-- The charge transferred in each cell is carried by one outgoing line. Arrays
and backgrounds need not agree between the two probes or volumes. -/
def probe (l : List Kind) (u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : FluxPump.Profile (Fin (m+1))) (A : Beam (Fin (m+1))),
    Axioms.A22 (protocol D A (fun i => (FluxPump.matter P l n 0 u i : ℂ)))

theorem gauss (l : List Kind) (u : ℝ) : probe D l u ↔ FluxPump.admits l 0 u := by
  constructor
  · intro h
    apply h.mono
    rintro n ⟨m,P,A,hA⟩
    have hz := conservation D A _ hA
    rw [← Complex.ofReal_sum,Complex.ofReal_eq_zero] at hz
    exact ⟨m,P,FluxPump.route P 0 l n 0 u (by rw [← FluxPump.net P,hz,zero_div])⟩
  · intro h
    apply h.mono
    rintro n ⟨m,P,E,hE⟩
    refine ⟨m,P,parallel _,(parallel_iff D _).mpr ?_⟩
    rw [← Complex.ofReal_sum,← funext hE,FluxPump.closed,Complex.ofReal_zero]

theorem family_test {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (probe D (copies m (family q r)) 0 ∧ probe D (copies m (family q r)) 1) ↔
      q = 2/3 ∧ r = -1 := by
  rw [gauss,gauss,FluxPump.family_iff hm q r]

theorem gauge_anomaly_cancellation {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (h₀ : probe D (copies m (family q r)) 0) (h₁ : probe D (copies m (family q r)) 1) :
    Consistent (family q r) :=
  (charges_forced q r).mpr ((family_test D hm q r).mp ⟨h₀,h₁⟩)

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
    ∃ E : Meter (ops 2), (¬Axioms.A22 (protocol E (parallel Unit) (fun _ => 1))) ∧
      ∀ m : ℕ, 0 < m → ∀ q r : ℝ,
        (probe E (copies m (family q r)) 0 ∧ probe E (copies m (family q r)) 1) ↔
          Consistent (family q r) := by
  obtain ⟨E⟩ := exists_meter rules
  exact ⟨E,single E,fun _ hm q r => (family_test E hm q r).trans (charges_forced q r).symm⟩
end Reconstruction
end
end Theory.FrameDetector
