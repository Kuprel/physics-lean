import CheckTransport
import CheckMatched
import math.WilsonSlope

/-!
# From a single stress correlation to a gap of the selected Hamiltonian

The stress criterion is a sufficient hypothesis. The finite limit of
the scalar is proved. The exponential rate of approach is still needed.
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

theorem slope (p : 0 < α) (h : E.StressTail α) (f : w ∈ Future C) :
    Slope (tracePair E.lattice T w) (WilsonShell.rate α) := by
  by_cases a : w = []
  · subst w
    exact slope_constant (kernel E.lattice T [] []) _
  exact E.transport_estimate p h f a

theorem stress_sparse (p : 0 < α) (h : E.StressTail α) :
    SparseBound E.lattice T (duration (WilsonShell.rate α)) :=
  fun _ f => (E.slope p h f).sparse (WilsonShell.rate_pos p) (path E.lattice E.readings f)

theorem stress_gap (p : 0 < α) (h : E.StressTail α) :
    Disjoint (operatorEnergies T) (Ioo 0 (α/4000000)) := by
  have a := WilsonShell.rate_pos p
  have t := duration_pos a
  have b := reflection_form E.lattice E.trajectory E.increasing E.readings
  have k := sparse_grid E.readings b t (E.stress_sparse p h)
  have q := phase_from_grid E.continuum.reconstruction E.readings
    E.continuum.phaseCorrelations b t k
  obtain ⟨P⟩ := E.continuum.vacuumSectors
  have z := gap_of_phase_square E.continuum.reconstruction P t q
  have j : WilsonDyadic.rate (duration (WilsonShell.rate α)) = α/4000000 := by
    have l : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
      norm_num
    have m : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [WilsonDyadic.rate,duration,l,WilsonShell.rate,WilsonShell.width]
    field_simp
    ring
  rwa [j] at z

end EuclideanData

end Reflected

open Reflected

variable {G : {g : GaugeGroup // g.IsSimple}}

/-- The Euclidean data from the specified run, at its actual refinement. -/
def MatchedModel.data (M : MatchedModel G) : EuclideanData M.hierarchy where
  reference := maxwellReference G.val
  lattice := M.matching.lattice
  trajectory := M.matching.trajectory
  values := M.matching.kernels
  fixed := M.matching.fixedPeriodLimits
  periods := M.model.indices
  increasing := M.model.strict
  continuum := M.refinement.continuum
  stress := M.refinement.continuum.ward.some

theorem MatchedModel.stress_gap (M : MatchedModel G) {α : ℝ} (p : 0 < α)
    (h : M.data.StressTail α) : Disjoint M.spectrum (Ioo 0 (α/4000000)) :=
  M.data.stress_gap p h

/-- A sufficient one-scalar target per group. The limit may mix phases. -/
theorem matched_of_stress
    (w : ∀ G, ∃ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧ M.data.StressTail α) :
    UnsolvedTargets.yangMillsGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,α,p,h⟩ := w G
  exact ⟨M,α/4000000,by positivity,M.stress_gap p h⟩

theorem matched_stress_test (construction : MatchingExistence)
    (estimate : ∀ G, ∀ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧ M.data.StressTail α) :
    UnsolvedTargets.yangMillsGap := by
  apply matched_of_stress
  intro G
  obtain ⟨M,_⟩ := matched_models construction G id strictMono_id
  exact ⟨M,estimate G M⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.stress_gap
#print axioms WilsonPublicCheck.MatchedModel.stress_gap
#print axioms WilsonPublicCheck.matched_of_stress
#print axioms WilsonPublicCheck.matched_stress_test
