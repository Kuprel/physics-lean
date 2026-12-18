import math.MetricLightSheets
import math.StaticExperiments

/-!
# Constructing finite null generators in a curved chart

The interval comes from the local existence theorem for the metric
connection. No curve, choice of parameter endpoint or completeness
assumption is supplied by the observer.
-/
namespace Theory
noncomputable section
open Matrix Curvature RayTransport RayBundle Rays Horizon
  MetricLightSheets Set Filter Topology

namespace LocalGenerators
variable {g q : Field} {p k : Pt}

def Realizes (a : Arc) (g q : Field) (p k : Pt) :=
  a.g = g ∧ a.q = q ∧ a.x 0 = p ∧ a.v 0 = k

/-- Orthonormal initial data for a smooth metric and its inverse. -/
structure Initial (g q : Field) (p k : Pt) : Prop where
  symmetric : gᵀ = g
  inverse : g * q = 1
  calibrated : atPoint g p = eta
  light : IsLightRay k
  nonzero : k ≠ 0

/-- One solution works on all sufficiently short closed intervals,
including both endpoints. The prescribed tangent fixes the affine scale. -/
theorem intervals (h : Initial g q p k) :
    ∃ L : ℝ, 0 < L ∧ ∀ l ∈ Icc 0 L,
      ∃ a : Arc, Realizes a g q p k ∧ a.length = l := by
  have hc := leviCivita_compatible (smoothD 4) g q h.symmetric h.inverse
  obtain ⟨x,v,hx,hv,ode⟩ := RayBundle.geodesic g q (LC g q) hc p k
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp ode
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro l hl
  have onArc : Generator (LC g q) x v l := by
    have near : ∀ t ∈ Icc 0 l, dist t 0 < δ := by
      intro t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans hl.2) (half_lt_self hδ)
    exact ⟨hl.1, fun t ht => (ball (near t ht)).1, fun t ht => (ball (near t ht)).2.1⟩
  let a : Arc := ⟨g,q,h.symmetric,h.inverse,x,v,l,onArc,by rw [hx,h.calibrated],
    by rw [hv]; exact h.light,by rw [hv]; exact h.nonzero⟩
  exact ⟨a,⟨rfl,rfl,hx,hv⟩,rfl⟩

/-- A positive-length generator with exactly the measured initial data. -/
theorem null_generator (h : Initial g q p k) :
    ∃ a : Arc, Realizes a g q p k ∧ 0 < a.length := by
  obtain ⟨L,hL,arcs⟩ := intervals h
  obtain ⟨a,start,len⟩ := arcs L ⟨hL.le,le_rfl⟩
  exact ⟨a,start,len.symm ▸ hL⟩

/-- Transport along the constructed arc supplies the screen, its first
cut and nonvanishing null tangents even at the endpoint. -/
theorem light_sheet (h : Initial g q p k) :
    ∃ a : Arc, Realizes a g q p k ∧ 0 < a.length ∧
      ∃ e : Extension a, ContDiffOn ℝ 1 e.path (Icc 0 a.length) ∧
        ∀ t ∈ Icc 0 a.length, a.v t ≠ 0 ∧ pair (atPoint g (a.x t)) (a.v t) (a.v t) = 0 := by
  obtain ⟨a,start,len⟩ := null_generator h
  obtain ⟨e⟩ := a.exists_extension
  refine ⟨a,start,len,e,e.regularity,?_⟩
  intro t ht
  rw [← start.1]
  exact e.null_tangent ht
/-- An orthonormal chart always admits nontrivial null initial data.
Taking the first spatial axis gives a concrete affinely parametrized ray. -/
theorem exists_light_sheet (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta) :
    ∃ (k : Pt) (a : Arc), k ≠ 0 ∧ IsLightRay k ∧ Realizes a g q p k ∧
      0 < a.length ∧ ∃ e : Extension a, ContDiffOn ℝ 1 e.path (Icc 0 a.length) ∧
        ∀ t ∈ Icc 0 a.length, a.v t ≠ 0 ∧ pair (atPoint g (a.x t)) (a.v t) (a.v t) = 0 := by
  let k : Pt := ![1,1,0,0]
  have light : IsLightRay k := (lightRay_vec _ _ _ _).mpr (by norm_num)
  have live : k ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1:ℝ) = 0)
  obtain ⟨a,ha,hl,e⟩ := light_sheet (show Initial g q p k from ⟨hg,hi,hp,light,live⟩)
  exact ⟨k,a,live,light,ha,hl,e⟩

end LocalGenerators
end
end Theory
