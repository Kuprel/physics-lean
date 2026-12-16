import FromAxioms.OrderSpeed
import FromAxioms.HistoryOrbits

/-!
# The exchange law with controlled propagation and one spectral bound

One common generator and energy origin calibrate the two time traces
and all momentum counters. A20 and A21 refer to the same physical
links, independently of which field operations can be implemented.
There is no sign assumption on the samples, no negative-window test
to supply, and no assumed independence of the interference readings.
-/
namespace FromAxioms.SourceStatistics
open SourceNode LaboratoryLimit LaboratoryCluster LocalVacuum QubitFromModel
  QuantumConsequences QuantumTheory WindowTests LorentzSpectrum PulseStatistics
  CausalPulses LabInterference HistoryOrbits
noncomputable section

variable {Generator : Type*} (spectrum : Generator → Set ℝ) (a22 : A22 spectrum)
  (g : Generator) (ref : ℝ)
  {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

/-- The calibration of a persistent count is independent of the sign
of its energy. The dark-window condition is proved below. -/
structure Scan (n : ℕ) where
  adj : ι → ι
  conj : F → F
  reverse : ∀ i f, star (B.source i f) = B.source (adj i) (conj f)
  up : ι → ℕ
  down : ι → ℕ
  rank : ∀ i, ∃ k, up i + down i = n + 2*k
  counters : ι → Counter rules P
  near : ∀ i, slope (counters i) (up i) (down i)
  persistent : ∀ i, BoostedEnergy.detects spectrum g ref (counters i)
  bound : ∀ i, WindowTests.tail (counters i)
  fourier : F →ₗ[ℂ] Four → ℂ
  compare : ∀ i f, calibrated (counters i) (B.source i f) (fun p => ‖fourier f p‖^2)

variable {spectrum g ref B rules P} {n : ℕ}

def probes (a22 : A22 spectrum) (Q : Scan spectrum g ref B rules P n) :
    Probes B rules P n where
  adj := Q.adj
  conj := Q.conj
  reverse := Q.reverse
  up := Q.up
  down := Q.down
  rank := Q.rank
  counters := Q.counters
  near := Q.near
  darkWindows i := BoostedEnergy.dark_windows spectrum a22 g ref _ (Q.persistent i)
  bound := Q.bound
  fourier := Q.fourier
  compare := Q.compare

variable (spectrum g ref B rules P)
  {X Link : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (src dst : Link → ObserverAction.Event X)
  (a20 : A20 (elapsed src dst)) (a21 : A21 (elapsed src dst) (distance src dst))
  (loc : F → Set (ObserverAction.Event X))

def atPort (D : Port (ops 2)) :=
    ∀ (s : State A) (hs : approximable rules P s),
      ∃ T : Translates s B, ∀ (n : ℕ) (Q : Scan spectrum g ref B rules P n),
        let φ := field (probes a22 Q) s hs T
        (∀ i, Q.adj (Q.adj i) = i) →
        (∀ i, Q.up (Q.adj i) = Q.up i) → (∀ i, Q.down (Q.adj i) = Q.down i) →
        (∃ i v, 0 < (s.mean (star (B.source i v) * B.source i v)).re ∧
          Nonempty (SpacetimeFields.Tests φ i)) →
        apart loc φ → ∀ U : Controls φ, registers src dst loc φ U D →
          ∀ i j f g, B.sep f g →
            (Even n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              LocalVacuum.X s B j g * LocalVacuum.X s B i f) ∧
            (Odd n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              -(LocalVacuum.X s B j g * LocalVacuum.X s B i f))

def exchangeLaw :=
  (∃ s : State A, approximable rules P s) ∧
  ∃ D : Port (ops 2), atPort spectrum a22 g ref B rules P src dst loc D

include a20 a21 in
theorem general_spin_statistics
    (generatedA : generated A) (motion : HistorySpectrum.compose B)
    (stationary : uniform rules P B)
    (left : measured (fun p => p.1.1) spectrum g ref B rules P (1,0))
    (right : measured (fun p => p.1.2) spectrum g ref B rules P (0,1)) :
    exchangeLaw spectrum a22 g ref B rules P src dst loc := by
  obtain ⟨ha,D,hd⟩ :=
    HistoryEnergy.general_spin_statistics B rules P ℝ generatedA motion stationary
  refine ⟨ha,D,fun s hs => ?_⟩
  obtain ⟨T,law⟩ := hd s hs (directions spectrum a22 g ref B rules P s hs left right)
  refine ⟨T,fun n Q adj up down active sep U access => ?_⟩
  exact law n (components (probes a22 Q) s hs) adj up down active U
    (undisturbed src dst a20 a21 loc _ U D sep access)

include a20 in
/-- With all continuous Lorentz frames, A20 gives A21 on these links. -/
theorem from_order
    (generatedA : generated A) (motion : HistorySpectrum.compose B)
    (stationary : uniform rules P B)
    (left : measured (fun p => p.1.1) spectrum g ref B rules P (1,0))
    (right : measured (fun p => p.1.2) spectrum g ref B rules P (0,1)) :
    exchangeLaw spectrum a22 g ref B rules P src dst loc :=
  general_spin_statistics spectrum a22 g ref B rules P src dst a20
    (OrderSpeed.finite_speed src dst a20) loc generatedA motion stationary left right

end
end FromAxioms.SourceStatistics
