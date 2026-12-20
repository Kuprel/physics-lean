import math.StrongContractions

/-!
# Strong approximation of an operator graph

A bounded operator gives an orthogonal projection in the doubled
space. Approximation of a vector in the graph or of a vector normal
to it determines the limit of the projections on that vector.
-/
namespace Theory.GraphLimit
noncomputable section
set_option autoImplicit false
open DoubleCommutant GraphDictionary Submodule Filter Topology
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def graph (A : H →L[ℂ] H) : Submodule ℂ (Pair H) :=
  (read true - A.comp (read false)).ker

theorem mem (A : H →L[ℂ] H) (z : Pair H) :
    z ∈ graph A ↔ z.ofLp.2 = A z.ofLp.1 := by
  change z.ofLp.2 - A z.ofLp.1 = 0 ↔ _
  exact sub_eq_zero

theorem closed (A : H →L[ℂ] H) : IsClosed (graph A : Set (Pair H)) :=
  (read true - A.comp (read false)).isClosed_ker

theorem together {x y : ℝ → H} {u v : H} (f : Tendsto x atTop (𝓝 u))
    (g : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun t => vec (x t) (y t)) atTop (𝓝 (vec u v)) :=
  (flat.symm.continuous.tendsto _).comp (f.prodMk_nhds g)

variable [CompleteSpace H]

instance projected (A : H →L[ℂ] H) : (graph A).HasOrthogonalProjection := by
  let : CompleteSpace (graph A) := (closed A).completeSpace_coe
  exact HasOrthogonalProjection.ofCompleteSpace _

theorem on_graph (A : H →L[ℂ] H) (x : H) :
    (graph A).starProjection (vec x (A x)) = vec x (A x) :=
  starProjection_eq_self_iff.mpr ((mem _ _).mpr rfl)

theorem on_normal (A : H →L[ℂ] H) (x : H) :
    (graph A).starProjection (vec (-(A.adjoint x)) x) = 0 := by
  rw [starProjection_apply_eq_zero_iff,mem_orthogonal]
  intro z hz
  change ⟪z.ofLp.1,-(A.adjoint x)⟫_ℂ + ⟪z.ofLp.2,x⟫_ℂ = 0
  rw [inner_neg_right,ContinuousLinearMap.adjoint_inner_right,(mem A z).mp hz,neg_add_cancel]

variable (A : ℝ → H →L[ℂ] H)

def projector (A : ℝ → H →L[ℂ] H) (t : ℝ) := (graph (A t)).starProjection

theorem contraction (t : ℝ) (x : Pair H) : ‖projector A t x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact norm_starProjection_apply_le _ _

theorem limit_on {x y : H} (h : Tendsto (fun t => A t x) atTop (𝓝 y)) :
    Tendsto (fun t => projector A t (vec x y)) atTop (𝓝 (vec x y)) := by
  have u := together (tendsto_const_nhds (x := x)) h
  refine StrongContractions.freeze (contraction A) u ?_
  simp only [projector,on_graph]
  exact u

theorem limit_normal {x y : H} (h : Tendsto (fun t => (A t).adjoint x) atTop (𝓝 y)) :
    Tendsto (fun t => projector A t (vec (-y) x)) atTop (𝓝 0) := by
  refine StrongContractions.freeze (contraction A)
    (together h.neg (tendsto_const_nhds (x := x))) ?_
  simp only [projector,on_normal]
  exact tendsto_const_nhds

end
end Theory.GraphLimit
