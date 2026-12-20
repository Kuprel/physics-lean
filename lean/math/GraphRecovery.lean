import math.BoundedTraceGraph

/-!
# Recovering closed domains from graph projections

Strong convergence of the bounded projections is equivalent, at the
level of membership, to approximating a point of the limiting graph
by points of the measured graphs. The input may vary with the height.
-/
namespace Theory.GraphLimit
noncomputable section
set_option autoImplicit false
open DoubleCommutant GraphDictionary Submodule Filter Topology
open RelativeGraph (vec)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Attained (A : ℝ → H →L[ℂ] H) (x y : H) : Prop :=
  ∃ u : ℝ → H, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun t => A t (u t)) atTop (𝓝 y)

def Approaches (A : ℝ → H →L[ℂ] H) (G : Submodule ℂ (Pair H))
    [G.HasOrthogonalProjection] : Prop :=
  ∀ z, Tendsto (fun t => projector A t z) atTop (𝓝 (G.starProjection z))

variable {A : ℝ → H →L[ℂ] H} {G : Submodule ℂ (Pair H)} [G.HasOrthogonalProjection]

theorem Approaches.blocks (h : Approaches A G) (b c : Bool) (x : H) :
    Tendsto (fun t => block (graph (A t)) b c x) atTop (𝓝 (block G b c x)) :=
  ((read b).continuous.tendsto _).comp (h (inject c x))

theorem Approaches.membership (h : Approaches A G) (x y : H) :
    Attained A x y ↔ vec x y ∈ G := by
  constructor
  · rintro ⟨u,hu,hv⟩
    have t := StrongContractions.freeze (contraction A) (together hu hv)
      (v := vec x y) (by simp only [projector,on_graph]; exact together hu hv)
    exact starProjection_eq_self_iff.mp (tendsto_nhds_unique (h _) t)
  intro m
  have u := h (vec x y)
  rw [starProjection_eq_self_iff.mpr m] at u
  refine ⟨fun t => read false (projector A t (vec x y)),
    ((read false).continuous.tendsto _).comp u,?_⟩
  have e (t : ℝ) : A t (read false (projector A t (vec x y))) =
      read true (projector A t (vec x y)) :=
    ((mem _ _).mp ((graph (A t)).starProjection_apply_mem _)).symm
  simp_rw [e]
  exact ((read true).continuous.tendsto _).comp u

end
end Theory.GraphLimit
