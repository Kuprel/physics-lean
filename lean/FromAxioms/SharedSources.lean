import FromAxioms.SourceAction
import FromAxioms.SourceStatistics

/-!
# All three predictions in one family of experiments

A single effect on the original bit supplies the two endpoint
preparations and the pulse readout. A19 and A20 use the same inertial
frames. One spectrum calibrates the two histories, field counters and
static energy values. The laboratory and field hypotheses in the
individual results remain visible.
-/
namespace FromAxioms.SharedSources
open Filter Topology ModelOperations BitProtocols Charges ChargeTests
  LabInterference SourceNode CausalPulses HistoryOrbits SourceStatistics
  LaboratoryLimit LaboratoryCluster LocalVacuum QubitFromModel QuantumTheory
  QuantumConsequences
noncomputable section

variable {X Generator Protocol Event Pair Screen : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (prob : Frame X → Protocol → Event → ℝ) (a19 : A19 prob)
  (spectrum : Generator → Set ℝ) (a22 : A22 spectrum) (g : Generator)
  (T : StaticTest Pair Screen) (a23 : A23 T) (a24 : A24 T) (a25 : A25 T) (a26 : A26 T)

section Readout
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (D : Port O) (a1 : A1 O) (a12 : A12 O)

def readings :=
  ∃ d : Bit O, D.yes d.low = 0 ∧ D.yes d.high = 1 ∧
    (∀ z, D.yes (record d a1 z) = TransitionMeter.click z) ∧
    (∀ m : ℕ, 0 < m → ∀ q r,
      probe d a1 prob (copies m (family q r)) 0 →
      probe d a1 prob (copies m (family q r)) 1 →
      Consistent (family q r) ∧ q = 2/3 ∧ r = -1) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (V : E → ℝ),
      Set.range V ⊆ spectrum g → IsClosed (Set.range V) → ContDiff ℝ 2 V →
      SourceAction.predictions d a1 prob T V

include a12 a19 a22 a23 a24 a25 a26 in
theorem calibrated : readings prob spectrum g T D a1 := by
  obtain ⟨u,hu,hl⟩ := ObservedTests.calibration D 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨v,hv,hh⟩ := ObservedTests.calibration D 1 ⟨zero_le_one,le_rfl⟩
  let d : Bit O := ⟨⟨u,hu⟩,⟨v,hv⟩,D.yes,O.valid _ D.available,by
    change D.yes u < D.yes v
    rw [hl,hh]
    exact zero_lt_one⟩
  refine ⟨d,hl,hh,?_,fun _ hm _ _ => gauge_anomaly_cancellation d a1 a12 prob a19 hm,?_⟩
  · intro z
    rw [response]
    simp [BitProtocols.output,d,hl,hh]
  · intro E _ _ _ V
    exact SourceAction.leading_gravity_matter_action d a1 a12 prob a19 T a23 a24 a25 a26
      spectrum a22 g V

end Readout

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A) (ref : ℝ)
  {Link : Type*} (src dst : Link → ObserverAction.Event X)
  (a20 : A20 (elapsed src dst)) (loc : F → Set (ObserverAction.Event X))

def joint :=
  (∃ s : State A, approximable rules P s) ∧
  ∃ D : Port (ops 2), (∃ a1 : A1 (ops 2), readings prob spectrum g T D a1) ∧
    atPort spectrum a22 g ref B rules P src dst loc D

include a19 a20 a23 a24 a25 a26 in
theorem predictions (a1 : A1 (ops 2)) (a12 : A12 (ops 2))
    (generatedA : generated A) (motion : HistorySpectrum.compose B)
    (stationary : uniform rules P B)
    (left : measured (fun p => p.1.1) spectrum g ref B rules P (1,0))
    (right : measured (fun p => p.1.2) spectrum g ref B rules P (0,1)) :
    joint prob spectrum a22 g T B rules P ref src dst loc := by
  obtain ⟨ha,D,h⟩ := from_order spectrum a22 g ref B rules P src dst a20 loc
    generatedA motion stationary left right
  exact ⟨ha,D,⟨a1,calibrated prob a19 spectrum a22 g T a23 a24 a25 a26 D a1 a12⟩,h⟩

end
end FromAxioms.SharedSources
