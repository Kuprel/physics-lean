import math.EvaporationReadability

/-!
# A countermodel for the weaker polynomial visibility condition

This argument is conditional on an initial setup for the construction.
The modified setup fails the incoming scalar calibration. It does not
supply a counterexample to the physical target with that calibration.
-/

namespace Theory.EvaporationReadability
open Filter EvaporationCopies EvaporationTag EvaporationCollapse EvaporationField EvaporationGeometry
open EvaporationInput EvaporationReadout EvaporationDynamics EvaporationOrder
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

/-- Even polynomial visibility, including its geometric and norm
restrictions, permits a phase-erasing experiment. -/
theorem counterexample (h : EvaporationQuestion.Ready S) :
    EvaporationQuestion.Negative (modified S) := by
  have e := energy_tight h.2.1
  refine ⟨visible h.1, ⟨⟨e.1.clips, e.1.tight⟩, ?_⟩, loses h.2.2⟩
  intro t ht
  exact ⟨(e.2 t ht).clips, (e.2 t ht).tight⟩

def modify (E : EvaporationProblem.Experiment) : EvaporationProblem.Experiment where
  input := Both E.input
  output := E.output
  labels := Labels E.labels
  setup := modified E.setup

theorem countermodel_iff : EvaporationQuestion.Countermodel ↔ EvaporationQuestion.Realizable := by
  constructor
  · rintro ⟨E,h⟩
    exact ⟨E,EvaporationQuestion.answers.mpr (.inr h)⟩
  · rintro ⟨E,h⟩
    exact ⟨modify E,counterexample h⟩

/-- This refutes the nonvacuous universal claim for the polynomial
test. It gives no independent existence proof for the physical class. -/
theorem not_forced : ¬ EvaporationQuestion.Forced := by
  intro h
  exact (EvaporationQuestion.forced_iff.mp h).2 (countermodel_iff.mpr h.1)

end
end Theory.EvaporationReadability
