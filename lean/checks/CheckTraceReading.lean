import checks.CheckTraceSpatial
import math.AbelMeasure
import math.AbelGrid

/-!
# A positive mass candidate in the selected Wilson vacuum

Take three rows of equidistant points with independent spacings.
Their energy inequalities imply a Laplace representation of the
normalized integral over one full spatial axis.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open RadialTrace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem rows : triples M.tracePair := by
  intro n c k b l a
  apply LaplaceTests.Positive.congr (spatial_positive M (box l k n) (grid a b c))
  intro t _
  exact grid_eq M.tracePair l k n a b c t

theorem along_line {t : ℝ} (p : 0 < t) :
    Integrable (fun y => M.tracePair (radius t y)) :=
  triples.finite (triples.profile (rows M) (trace_cluster M)) (rows M) p

theorem reading_measure : ∃ μ, LaplaceTests.Represents (RadialTrace.reading M.tracePair) μ :=
  triples.measure (rows M) (trace_cluster M)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.rows
#print axioms WilsonPublicCheck.Trace.along_line
#print axioms WilsonPublicCheck.Trace.reading_measure
