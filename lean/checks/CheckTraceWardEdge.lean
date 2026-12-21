import checks.CheckTraceWardSpectrum
import checks.CheckTraceInfrared
import checks.CheckGapMixture

/-!
# A necessary equality of decay rates for a visible lightest scalar

The selected density can miss part of the spectrum. If it does, the
stress trace necessarily misses those states too.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
  {v : M.hierarchy.H.carrier} {m a b : ℝ} {S : Set ℝ}

open Motion
open Charge (selectedRate)
open MassLaplace

theorem selected_threshold : mass M (Iio (selectedRate M)) = 0 :=
  stress_threshold M ((Charge.rate_iff M).mp le_rfl)

theorem selected_bound (p : component M {m} ≠ 0) : selectedRate M ≤ m :=
  le_of_not_gt fun e => ((particle M).mp p).ne' (measure_mono_null
    (singleton_subset_iff.mpr e) (selected_threshold M))

theorem visible_edge (z : component M {threshold M} ≠ 0) :
    selectedRate M = threshold M :=
  le_antisymm (selected_bound M z) ((le_max_right _ _).trans (Charge.comparison M).1)

theorem pure_edge (s : Subsingleton M.hierarchy.Character) (z : component M {threshold M} ≠ 0) :
    M.energyRate = threshold M :=
  (Charge.pure_rate M s).trans (visible_edge M z)

theorem stress_criterion :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) mass ↔
      ∃ N : MatchedModel G, Disjoint N.spectrum (Ioo 0 (selectedRate N)) ∧
        ∃ η : ℝ, 0 < η ∧ isolated (mass N) (selectedRate N) η := by
  rw [endpoint_iff]
  constructor
  · rintro ⟨N,η,d,e⟩
    have j := visible_edge N ((at_threshold N η).mp e).1
    refine ⟨N,?_⟩
    rw [j]
    exact ⟨(gap_iff N).mpr le_rfl,η,d,e⟩
  rintro ⟨N,h,η,d,e⟩
  have r := le_antisymm ((gap_iff N).mp h) ((le_max_right _ _).trans (Charge.comparison N).1)
  exact ⟨N,η,d,r ▸ e⟩

theorem selected_test :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) mass ↔
      ∃ N : MatchedModel G, Disjoint N.spectrum (Ioo 0 (selectedRate N)) ∧
        ∃ η : ℝ, 0 < η ∧ ∃ᶠ n in atTop,
          three (Real.exp (-selectedRate N)) (Real.exp (-(selectedRate N+η))) (scalarData N) n := by
  rw [stress_criterion]
  apply exists_congr
  intro N
  apply and_congr_right
  intro _
  apply exists_congr
  intro η
  exact and_congr_right fun d => three_iff (mass_reading N) (selected_threshold N) d

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.selected_threshold
#print axioms WilsonPublicCheck.Trace.selected_bound
#print axioms WilsonPublicCheck.Trace.visible_edge
#print axioms WilsonPublicCheck.Trace.pure_edge
#print axioms WilsonPublicCheck.Trace.stress_criterion
#print axioms WilsonPublicCheck.Trace.selected_test
