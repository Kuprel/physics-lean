import math.CyclicIsometry

/-!
# Strong continuity on a total family

Checking continuity on a total set suffices for a family of unitaries.
Continuity persists under inversion and evaluation at moving vectors.
-/

namespace Theory.CyclicIsometry
noncomputable section
open Filter Topology
variable {X H I : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : X → H ≃ₗᵢ[ℂ] H}

def Strong (U : X → H ≃ₗᵢ[ℂ] H) := ∀ v, Continuous (fun x => U x v)

theorem Strong.apply {f : X → H} (h : Strong U) (hf : Continuous f) :
    Continuous (fun x => U x (f x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((h (f x)).tendsto x).congr_dist
  simp only [LinearIsometryEquiv.dist_map,dist_comm (f x)]
  exact tendsto_iff_dist_tendsto_zero.mp (hf.tendsto x)

theorem Strong.inverse (h : Strong U) : Strong (fun x => (U x).symm) := by
  intro v
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := tendsto_iff_dist_tendsto_zero.mp ((h ((U x).symm v)).tendsto x)
  rw [(U x).apply_symm_apply] at e
  refine e.congr' (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← (U y).dist_map ((U y).symm v), (U y).apply_symm_apply,dist_comm]

theorem strong_of_total [CompleteSpace H] {a : I → H} (ha : Total a)
    (h : ∀ i, Continuous (fun x => U x (a i))) : Strong U := by
  let L : Submodule ℂ H := {
    carrier := {v | Continuous (fun x => U x v)}
    zero_mem' := by simp; exact continuous_const
    add_mem' := by
      intro v w hv hw
      simp only [Set.mem_ofPred_eq,map_add] at *
      exact hv.add hw
    smul_mem' := by
      intro c v hv
      simp only [Set.mem_ofPred_eq,map_smul] at *
      exact continuous_const.smul hv }
  have closed : IsClosed (L : Set H) := by
    apply isClosed_of_closure_subset
    intro v hv
    change Continuous (fun x => U x v)
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨w,hw,d⟩ := Metric.mem_closure_iff.mp hv (ε/3) (by positivity)
    have c : Continuous (fun y => U y w) := hw
    filter_upwards [Metric.tendsto_nhds.mp (c.tendsto x) (ε/3) (by positivity)] with y dy
    have e := dist_triangle (U y v) (U y w) (U x v)
    have f := dist_triangle (U y w) (U x w) (U x v)
    rw [LinearIsometryEquiv.dist_map] at e
    rw [LinearIsometryEquiv.dist_map,dist_comm w v] at f
    linarith
  have top := full ha (S := L) closed h
  exact fun v => show v ∈ L from top.symm ▸ Submodule.mem_top

end
end Theory.CyclicIsometry
