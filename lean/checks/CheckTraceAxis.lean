import checks.CheckTracePairs
import checks.CheckTracePole

/-!
# The physical spectrum bounds the actual selected trace

The two real-time test slots coalesce in the smearing limit.
Their imaginary heights stay distinct. The two-point function at
symmetric times is therefore the diagonal reading of the same kernel.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat

def correlation (T : Hierarchy C) (x : Points 2) :=
  (T.correlation (some T.selected) (pairTags T) x).re

theorem on_axis (h : T.Reconstructed) (P : Phases T) {x : Points 2} {r : ℝ}
    (p : 0 < r) (t : time (x 1) - time (x 0) = r) (e : spatial (x 1) = spatial (x 0)) :
    correlation T x = kernel P r (0,0) := by
  let a := time (x 0)/r
  let b := Sparse.site (spatial (x 0)) 0
  have k (i : Fin 2) : time (x i) = r * (stepTime 1 i + a) := by
    fin_cases i
    · change time (x 0) = r * (0 + time (x 0)/r)
      rw [zero_add,mul_div_cancel₀ _ p.ne']
    change time (x 1) = r * (1 + time (x 0)/r)
    rw [mul_add,mul_one,mul_div_cancel₀ _ p.ne']
    linarith
  have s : StrictMono (fun i => time (x i)) := by
    simp_rw [k]
    exact fun _ _ v => mul_lt_mul_of_pos_left (add_lt_add_left (steps v) a) p
  have g : imaginaryTimes x =
      complexShift r (fun i => stepTime 1 i + a) (Sparse.offset 2 b) := by
    funext i
    change (time (x i) : ℂ)*Complex.I = (time b : ℂ) + _
    rw [k,show time b = 0 from Sparse.site_time _ _,Complex.ofReal_zero,zero_add]
  have j : spatialPoints x = spatialPoints (Sparse.offset 2 b) := by
    funext i
    change spatial (x i) = spatial b
    rw [show spatial b = spatial (x 0) from Sparse.site_space _ _]
    fin_cases i
    · rfl
    exact e
  have v := move_trace h P a b p 0
  rw [zero_add] at v
  rw [correlation,← (P.source T.selected).euclidean 2 (pairTags T) x s,g,j]
  have z : points (0,0) = 0 := by
    apply unpack.injective
    rfl
  rw [kernel,realKernel,z]
  exact v

theorem at_origin (h : T.Reconstructed) (P : Phases T) {r : ℝ} (p : 0 < r) :
    (T.traceTwo r).re = kernel P r (0,0) := by
  apply on_axis h P (x := timePair r) p
  · change r/2 - -(r/2) = r
    ring
  apply WithLp.ofLp_injective 2
  funext j
  simp [spatial,timePair]

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem trace_origin (P : Phases M.hierarchy) {r : ℝ} (p : 0 < r) :
    M.tracePair r = kernel P r (0,0) :=
  at_origin M.properties.1 P p

theorem trace_nonneg {r : ℝ} (p : 0 < r) : 0 ≤ M.tracePair r := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  rw [trace_origin M P p]
  exact (zero_data M.properties.1 M.refinement.continuum.trace P).at_point _ p

theorem trace_decay {m r t : ℝ} (d : Disjoint M.spectrum (Ioo 0 m)) (p : 0 < r) (q : r ≤ t) :
    M.tracePair t ≤ Real.exp (-m * (t-r)) * M.tracePair r := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  rw [trace_origin M P p,trace_origin M P (p.trans_le q)]
  exact (data M.properties.1 M.refinement.continuum.trace P d).point_decay _ p q

theorem trace_cluster : Tendsto M.tracePair atTop (𝓝 0) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  apply ((zero_data M.properties.1 M.refinement.continuum.trace P).cluster 0).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (trace_origin M P hr).symm

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.correlation
#print axioms WilsonPublicCheck.Trace.on_axis
#print axioms WilsonPublicCheck.Trace.at_origin
#print axioms WilsonPublicCheck.Trace.trace_origin
#print axioms WilsonPublicCheck.Trace.trace_nonneg
#print axioms WilsonPublicCheck.Trace.trace_decay
#print axioms WilsonPublicCheck.Trace.trace_cluster
