import CheckEnergyDensity
import CheckStressGapValues

/-!
# Only the reflected energy density is needed

Use the diagonal tensor on slightly tilted axes to control mixed
entries. The test on the Wilson mixture still requires a quantitative
large-time estimate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

theorem energy_gap (p : 0 < α) (h : E.Fast α E.energy) :
    Disjoint (operatorEnergies T) (Ioo 0 (α/8000000)) := by
  rw [show α/8000000 = α/2/4000000 by ring]
  exact E.stress_gap (half_pos p) (E.energy_total p h)

end EuclideanData

end Reflected

theorem matched_of_energy
    (w : ∀ G, ∃ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧ M.data.Fast α M.data.energy) :
    MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,α,p,h⟩ := w G
  exact ⟨M,α/8000000,by positivity,M.data.energy_gap p h⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.energy_gap
#print axioms WilsonPublicCheck.matched_of_energy
