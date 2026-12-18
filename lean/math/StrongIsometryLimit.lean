import math.CyclicIsometry

/-!
# Strong limits on a total family

A pointwise limit of unitary maps may lose surjectivity. Convergence
on a total family gives an isometry and strong convergence everywhere.
-/
namespace Theory.StrongIsometryLimit
open Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {E J ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (L : Filter J) (U : J → E ≃ₗᵢ[ℂ] E) (W : E →ₗᵢ[ℂ] E)

def agreement : Submodule ℂ E where
  carrier := {x | Tendsto (fun t => U t x) L (𝓝 (W x))}
  zero_mem' := by simp; exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_smul] using hx.const_smul c

theorem closed : IsClosed (agreement L U W : Set E) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  change Tendsto (fun t => U t y) L (𝓝 (W y)) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with t ht
  have h := dist_triangle4_right (U t x) (W x) (U t y) (W y)
  rw [(U t).isometry.dist_eq,W.isometry.dist_eq] at h
  linarith

theorem exists_limit [CompleteSpace E] [L.NeBot] (a : ι → E) (ha : CyclicIsometry.Total a)
    (h : ∀ i, ∃ x : E, Tendsto (fun t => U t (a i)) L (𝓝 x)) :
    ∃ V : E →ₗᵢ[ℂ] E, ∀ x, Tendsto (fun t => U t x) L (𝓝 (V x)) := by
  choose b hb using h
  have gram (i j) : ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ := by
    have k := (hb i).inner (𝕜 := ℂ) (hb j)
    simp only [LinearIsometryEquiv.inner_map_map] at k
    exact tendsto_nhds_unique tendsto_const_nhds k
  obtain ⟨V,hv⟩ := CyclicIsometry.extension a b ha gram
  have full := CyclicIsometry.full ha (closed L U V) (fun i => by
    change Tendsto (fun t => U t (a i)) L (𝓝 (V (a i)))
    rw [hv]
    exact hb i)
  exact ⟨V,fun x => show x ∈ agreement L U V by rw [full]; trivial⟩

end
end Theory.StrongIsometryLimit
