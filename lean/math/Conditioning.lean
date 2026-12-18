import math.TestCones
import math.SeparateLabs

namespace Theory.TestCones
open StateCount Apart Products Set
noncomputable section

variable {A B P : StateCount.System}

/-- Only directly attainable joint test probabilities occur here. -/
def Odds (T : LocalTomography A B P) (E : Tests A) (F : Tests B) : Prop :=
  ∀ z ∈ P.cone, ∀ e ∈ E, ∀ f ∈ F, 0 ≤ f (slice (T.table z) e)

variable (T : LocalTomography A B P) (D : TestsFor A) (R : TestsFor B)

theorem conditioning (hc : Complete R.tests) (ho : Odds T D.tests R.tests) :
    Conditions T D.weight D.tests := by
  intro z hz e he
  exact ⟨(hc _).mpr (ho z hz e he), (hc _).mpr (ho z hz _ (D.complement e he))⟩

theorem conditioning_iff (hc : Complete R.tests) :
    Conditions T D.weight D.tests ↔ Odds T D.tests R.tests :=
  ⟨fun h z hz e he _ hf => R.valid _ hf _ (h z hz e he).1,conditioning T D R hc⟩

def setup {J : Tests P} (hc : Complete R.tests) (hj : Complete J)
    (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests (base D.weight) (base R.weight)) :
    Setup T :=
  ⟨D.weight,R.weight,D.tests,D.separates,conditioning T D R hc ho,
    R.compact (closed_of_complete hc),closed_of_complete hj,labs⟩

theorem products {I J : Type*} (hc : Complete R.tests) (hp : ClosedCone P)
    (ho : Odds T D.tests R.tests) (labs : SeparateLabs T D.weight R.weight D.tests I J) :
    ProductPreparations T :=
  products_of_separate_labs T _ _ _ D.separates (conditioning T D R hc ho)
    (R.compact (closed_of_complete hc)) hp labs
end
end Theory.TestCones
