import math.LaboratoryCluster
import physics.HistoryStatistics

namespace Theory.LaboratoryCluster
open Filter Topology Metric LaboratoryLimit QuantumConsequences QubitFromModel
  QuantumTheory LocalVacuum HistoryStatistics LabInterference
noncomputable section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (h : generated A)

section Samples
variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

omit [StarModule ℂ A] in
theorem finite_state (k : ℕ) : ∃ s : State A, ∀ a, s.mean a = average rules P a k :=
  ⟨finiteState rules P k, fun _ => rfl⟩

def approximable (s : State A) := Approximable (finiteState rules P) s

include h in
theorem experiments : ∃ s : State A, approximable rules P s :=
  exists_approximable h (finiteState rules P)

variable {ι F : Type*} [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)

/-- Translation comparisons can be made before passing to any limit. -/
def uniform := ∀ t u a, Tendsto
  (fun k => average rules P (B.move t u a) k - average rules P a k) atTop (𝓝 0)

omit [StarModule ℂ A] in
theorem stationary (s : State A) (hs : approximable rules P s) (hu : uniform rules P B)
    (t u : ℝ) (a : A) : s.mean (B.move t u a) = s.mean a := by
  exact Approximable.equal (finiteState rules P) hs _ _ (hu t u a)

include h in
/-- One port works for all jointly approximable states. The energy
tests are imposed on the state in use. A limit is available even
when there is more than one choice. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : uniform rules P B) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ s : State A, approximable rules P s →
      (∀ t u a, s.mean (B.move t u a) = s.mean a) ∧
      (EnergyWindows B s → ∃ T : Translates s B, Law B s T D E) := by
  obtain ⟨D⟩ := exists_port rules
  refine ⟨experiments h rules P,D,fun s hs => ?_⟩
  have same := stationary rules P B s hs hu
  refine ⟨same,fun win => ?_⟩
  exact ⟨win.translates B same, exchange B s _ D E⟩
end Samples
end
end Theory.LaboratoryCluster
