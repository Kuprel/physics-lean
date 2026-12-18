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

structure Frames : Prop where
  uniform : ∀ t u a, Tendsto
    (fun k => average rules P (B.move t u a) k - average rules P a k) atTop (𝓝 0)
  along₁ : ∀ (v : (s₀).model.F) a u,
    resolved (fun t => inner ℂ v ((s₀).model.j (B.move t u a)))
  along₂ : ∀ (v : (s₀).model.F) a t,
    resolved (fun u => inner ℂ v ((s₀).model.j (B.move t u a)))

variable (K : Frames rules P h B)

theorem translates (K : Frames rules P h B) : Translates s₀ B where
  stationary t u a := sub_eq_zero.mp (tendsto_nhds_unique
    ((moments rules P h (B.move t u a)).sub (moments rules P h a)) (K.uniform t u a))
  future₁ v a u := energy_floor (K.along₁ v a u)
  future₂ v a t := energy_floor (K.along₂ v a t)

/-- The state, translation law and physical port are conclusions. The
nonzero response required by Law concerns the measured second moment. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Frames rules P h B) :
    ∃ s : State A, (∀ a, Tendsto (average rules P a) atTop (𝓝 (s.mean a))) ∧
      ∃ (T : Translates s B) (D : Port (ops 2)), Law B s T D E := by
  obtain ⟨D⟩ := exists_port rules
  exact ⟨s₀,moments rules P h,translates rules P h B K,D,exchange B _ _ _ E⟩
end
end Theory.HistoryStatistics
