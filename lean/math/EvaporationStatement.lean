import math.EvaporationApparatus
import math.EvaporationQuestion

/-!
# The physical evaporation targets

The source, the localized detector and the radiation readout must be
calibrated independently of the recovery claim. The same requirements
apply on both sides. The polynomial visibility condition is now a
consequence of the source calibration.

It is not known whether any experiment meets the requirements. `Possible`
is the target U22. By a proof on paper, every experiment that is `Ready`
gives one that is `Ready` and `Negative`. Add qubits of zero energy to K and
to the hidden labels, and entangle them on all states of K orthogonal to the
vacuum. Transform the probes, the charges and the total Hamiltonian in the
same way. Every requirement still holds. So `Realizable` implies
`Countermodel`, and `Forced` is false. Such a countermodel need not lose any
information. A `Positive` experiment may in turn return part of the state in
idle states of zero energy in K, because no requirement ties them to the
probes.
-/

namespace Theory.EvaporationStatement
open EvaporationCollapse EvaporationAccounting EvaporationOrder EvaporationApparatus
open EvaporationProblem

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

def Ready (S : Setup H K J) : Prop := Calibrated S ∧ EnergyTight S ∧ Qualified S

def Positive (S : Setup H K J) : Prop := Calibrated S ∧ EnergyTight S ∧ Recovery S

def Negative (S : Setup H K J) : Prop := Calibrated S ∧ EnergyTight S ∧ Failure S

variable {S : Setup H K J}

theorem Ready.visible (h : Ready S) : EvaporationInput.Visible S := by
  obtain ⟨hi,_,e,hv⟩ := h
  exact hi.visible hv.physical.setup

theorem Ready.polynomial (h : Ready S) : EvaporationQuestion.Ready S :=
  ⟨h.visible,h.2⟩

theorem positive_tests : Positive S ↔ Calibrated S ∧ EnergyTight S ∧ PositiveTests S :=
  and_congr_right fun _ => and_congr_right fun _ => EvaporationProblem.positive_tests

theorem negative_tests : Negative S ↔ Calibrated S ∧ EnergyTight S ∧ NegativeTests S :=
  and_congr_right fun _ => and_congr_right fun _ => EvaporationProblem.negative_tests

theorem fixed_positive : Positive S ↔ Ready S ∧ Unitary S Procedure.cutoffFirst := by
  simp only [Positive,recovery_fixed,Ready,and_assoc]

theorem fixed_negative : Negative S ↔ Ready S ∧ ¬ Unitary S Procedure.cutoffFirst := by
  simp only [Negative,failure_fixed,Ready,and_assoc]

theorem exclusive (hp : Positive S) (hn : Negative S) : False :=
  EvaporationProblem.exclusive hp.2.2 hn.2.2

theorem answers : Ready S ↔ Positive S ∨ Negative S := by
  rw [fixed_positive,fixed_negative]
  tauto

theorem Positive.polynomial (h : Positive S) : EvaporationQuestion.Positive S :=
  ⟨((fixed_positive.mp h).1).visible,h.2⟩

theorem Negative.polynomial (h : Negative S) : EvaporationQuestion.Negative S :=
  ⟨((fixed_negative.mp h).1).visible,h.2⟩

theorem specified {e : Evidence S} (h : Valid e) (hi : Calibrated S) (hc : EnergyTight S) :
    (Positive S ↔ Unitary S e.order) ∧ (Negative S ↔ ¬ Unitary S e.order) := by
  have hr : Ready S := ⟨hi,hc,e,h⟩
  rw [fixed_positive,fixed_negative,and_iff_right hr,and_iff_right hr,h.order]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Existence of an experiment meeting the physical conditions.
No choice between the two verdicts occurs in this definition. -/
def Realizable : Prop := ∃ E : Experiment, Ready E.setup

def Possible : Prop := ∃ E : Experiment, Positive E.setup

def Countermodel : Prop := ∃ E : Experiment, Negative E.setup

/-- The conditions force recovery nonvacuously, across choices of
the microscopic dynamics as well as all other experiment data. -/
def Forced : Prop := Realizable ∧ ∀ E : Experiment, Ready E.setup → Positive E.setup

theorem realizable_iff : Realizable ↔ Possible ∨ Countermodel := by
  simp only [Realizable,Possible,Countermodel,answers,exists_or]

theorem forced_iff : Forced ↔ Possible ∧ ¬ Countermodel := by
  constructor
  · rintro ⟨⟨E,he⟩,h⟩
    refine ⟨⟨E,h E he⟩,?_⟩
    rintro ⟨F,hf⟩
    exact exclusive (h F (answers.mpr (.inr hf))) hf
  · rintro ⟨⟨E,he⟩,hn⟩
    refine ⟨⟨E,answers.mpr (.inl he)⟩,?_⟩
    intro F hf
    exact (answers.mp hf).resolve_right fun h => hn ⟨F,h⟩

theorem forced_tests :
    Forced ↔ (∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ PositiveTests E.setup) ∧
      ¬ ∃ E : Experiment, Calibrated E.setup ∧ EnergyTight E.setup ∧ NegativeTests E.setup := by
  simp only [forced_iff,Possible,Countermodel,positive_tests,negative_tests]

/-- Under the separate existence hypothesis the two answers to
the universal question are exact negations of one another. -/
theorem dichotomy (hex : Realizable) : ¬ Forced ↔ Countermodel := by
  constructor
  · intro hn
    by_contra hf
    exact hn (forced_iff.mpr ⟨(realizable_iff.mp hex).resolve_right hf,hf⟩)
  · exact fun hf h => (forced_iff.mp h).2 hf

end Theory.EvaporationStatement
