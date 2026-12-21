import checks.CheckTraceRecenter
import checks.CheckTraceKernel
import math.TraceCluster

/-!
# Recentering at sharp pairs of points

The two compact probes shrink independently of the common shift.
Only continuity strictly inside the time tube is needed.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat

theorem determine {W V : Points 2 → ℂ} (c : Continuous W) (d : Continuous V)
    (u : ∃ A, ∀ z, ‖W z‖ ≤ A) (v : ∃ A, ∀ z, ‖V z‖ ≤ A)
    (e : ∀ f : Fin 2 → YangMills.TestFunction,
      (∫ z, W z * tensorTest f z) = ∫ z, V z * tensorTest f z) (p : Points 2) :
    (W p).re = (V p).re := by
  have eq : points (p 0,p 1) = p := unpack.left_inv p
  have a := sharp (real_bounded c u) (p 0) (p 1)
  have b := sharp (real_bounded d v) (p 0) (p 1)
  have h := tendsto_nhds_unique a (b.congr fun n => by
    rw [real_pair c u,real_pair d v,e])
  simpa only [realKernel,eq] using h

theorem same_ray (P : Phases T) (x : T.Character) (v : Fin 2 → C.Token)
    (y : Fin 2 → ℝ) (a : ℝ) (b : Spacetime) (u : StrictMono y) {r : ℝ} (hr : 0 < r)
    (p : Points 2) :
    (Sparse.ray P x v (fun i => y i + a) r (p + Sparse.offset 2 b)).re =
      (Sparse.ray P x v y r p).re := by
  have w := Sparse.ray_law P x v (fun i => y i + a) (fun _ _ h => add_lt_add_left (u h) a)
  have d := Sparse.ray_law P x v y u
  obtain ⟨A,c⟩ := w.strip _ hr
  obtain ⟨B,e⟩ := d.strip _ hr
  exact determine (W := fun z => Sparse.ray P x v (fun i => y i + a) r (z + Sparse.offset 2 b))
    ((w.regular _ hr).comp (continuous_id'.add continuous_const)) (d.regular _ hr)
    ⟨A,fun _ => c _ le_rfl _⟩ ⟨B,e _ le_rfl⟩
    (fun f => Sparse.ray_recenter P x v y a b u f hr) p

theorem move_trace (h : T.Reconstructed) (P : Phases T)
    (a : ℝ) (b : Spacetime) {r : ℝ} (hr : 0 < r) (p : Points 2) :
    ((P.source T.selected).wave 2
      (complexShift r (fun i => stepTime 1 i + a) (p + Sparse.offset 2 b))
      (spatialPoints (p + Sparse.offset 2 b)) (labels T)).re = (wave P r p).re := by
  obtain ⟨v,e⟩ := h.represents (⟨4,T.centeredTrace⟩ : T.Tag)
  have eq : labels T = Sparse.fields T (fun _ : Fin 2 => v) := by
    funext i
    exact (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  unfold wave
  rw [eq]
  exact same_ray P T.selected _ _ a b steps hr p

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.determine
#print axioms WilsonPublicCheck.Trace.same_ray
#print axioms WilsonPublicCheck.Trace.move_trace
