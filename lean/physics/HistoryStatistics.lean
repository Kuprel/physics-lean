import math.HistoryStatistics
import physics.LabInterference
import physics.LaboratoryLimit

namespace Theory.HistoryStatistics
open Filter Topology MeasureTheory Metric LaboratoryLimit LocalVacuum
  SpectralUniqueness QubitFromModel QuantumConsequences QuantumTheory
  LabInterference PulseStatistics
noncomputable section

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [AddCommGroup F] [Module ℂ F] {systems : ℕ → StateCount.System}
    {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H]
    {ρ : G →* (V →L[ℝ] V)} {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
    (rules : Rules M ops) (P : Samples ops A) (h : converges rules P)
    (B : Histories A ι F)

local notation "s₀" => LaboratoryLimit.limit rules P h

abbrev Frames := FramesAlong B (finiteState rules P) atTop h

theorem translates (K : Frames rules P h B) : Translates s₀ B :=
  (frames_iff B (finiteState rules P) atTop h).mp K

/-- The state, translation law and physical port are conclusions. The exchange law asks for a nonzero second moment
and for reversible pulses on two copies of the history domain. No such pulses are known for free Bose fields. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Frames rules P h B) :
    ∃ s : State A, (∀ a, Tendsto (average rules P a) atTop (𝓝 (s.mean a))) ∧
      ∃ (T : Translates s B) (D : Port (ops 2)), Law B s T D E := by
  obtain ⟨D⟩ := exists_port rules
  obtain ⟨s,hs,T,law⟩ := limit_exchange B (O := ops 2) E (finiteState rules P) atTop h K
  exact ⟨s,hs,T,D,law D⟩
end
end Theory.HistoryStatistics
