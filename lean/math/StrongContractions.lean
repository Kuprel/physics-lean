import math.GraphDictionary

/-!
# Strong limits with uniformly bounded operator norms

Convergence on a set of vectors extends to its closed linear span
for contractions. The moving-input lemma also works with a common
bound greater than one.
-/
namespace Theory.StrongContractions
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {L : Filter ι} {A : ι → H →L[ℂ] H}

theorem replace {x y : ι → H} {v : H} {C : ℝ}
    (b : ∀ i u, ‖A i u‖ ≤ C * ‖u‖) (d : Tendsto (fun i => x i - y i) L (𝓝 0))
    (e : Tendsto (fun i => A i (y i)) L (𝓝 v)) :
    Tendsto (fun i => A i (x i)) L (𝓝 v) := by
  have t := d.norm.const_mul C
  rw [norm_zero,mul_zero] at t
  have u : Tendsto (fun i => A i (x i - y i)) L (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => b i _) t)
  simpa only [map_sub,sub_add_cancel,zero_add] using u.add e

theorem moving {x : ι → H} {u v : H} {C : ℝ}
    (b : ∀ i z, ‖A i z‖ ≤ C * ‖z‖) (d : Tendsto x L (𝓝 u))
    (e : Tendsto (fun i => A i u) L (𝓝 v)) :
    Tendsto (fun i => A i (x i)) L (𝓝 v) :=
  replace (y := fun _ => u) b (by simpa using d.sub (tendsto_const_nhds (x := u))) e

theorem freeze {x : ι → H} {u v : H} {C : ℝ}
    (b : ∀ i z, ‖A i z‖ ≤ C * ‖z‖) (d : Tendsto x L (𝓝 u))
    (e : Tendsto (fun i => A i (x i)) L (𝓝 v)) :
    Tendsto (fun i => A i u) L (𝓝 v) :=
  replace (x := fun _ => u) b (by simpa using (tendsto_const_nhds (x := u)).sub d) e

def agreement (L : Filter ι) (A : ι → H →L[ℂ] H) (B : H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | Tendsto (fun i => A i x) L (𝓝 (B x))}
  zero_mem' := by simp; exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    simpa only [map_smul] using hx.const_smul c

theorem closed (L : Filter ι) {B : H →L[ℂ] H}
    (b : ∀ i z, ‖A i z‖ ≤ ‖z‖) (c : ∀ z, ‖B z‖ ≤ ‖z‖) :
    IsClosed (agreement L A B : Set H) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  change Tendsto (fun i => A i y) L (𝓝 (B y)) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with i hi
  have h := dist_triangle4_right (A i x) (B x) (A i y) (B y)
  have p : dist (A i x) (A i y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact b _ _
  have q : dist (B x) (B y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact c _
  linarith

end
end Theory.StrongContractions
