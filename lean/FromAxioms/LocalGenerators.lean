import FromAxioms.MetricLightSheets
import FromAxioms.PhysicalSources

/-!
# Constructing finite null generators in a curved chart

The interval comes from the local existence theorem for the metric
connection. No curve, choice of parameter endpoint or completeness
assumption is supplied by the observer.
-/
namespace FromAxioms
noncomputable section
open SourceNode Matrix Curvature RayTransport RayBundle Rays Horizon
  MetricLightSheets Set Filter Topology

/-- A19 for an inertial chart at the starting event. Field entries are
smooth functions. The metric is orthonormal at the origin of the trial. -/
structure SourceNode.A19.nullChart (g q : Field) (p k : Pt) : Prop where
  symmetric : gᵀ = g
  inverse : g * q = 1
  calibrated : atPoint g p = eta
  light : IsLightRay k
  nonzero : k ≠ 0

namespace LocalGenerators
variable {g q : Field} {p k : Pt}

def Realizes (a : Arc) (g q : Field) (p k : Pt) :=
  a.g = g ∧ a.q = q ∧ a.x 0 = p ∧ a.v 0 = k

/-- One solution works on all sufficiently short closed intervals,
including both endpoints. The prescribed tangent fixes the affine scale. -/
theorem intervals (h : A19.nullChart g q p k) :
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
theorem null_generator (h : A19.nullChart g q p k) :
    ∃ a : Arc, Realizes a g q p k ∧ 0 < a.length := by
  obtain ⟨L,hL,arcs⟩ := intervals h
  obtain ⟨a,start,len⟩ := arcs L ⟨hL.le,le_rfl⟩
  exact ⟨a,start,len.symm ▸ hL⟩

/-- Transport along the constructed arc supplies the screen, its first
cut and nonvanishing null tangents even at the endpoint. -/
theorem light_sheet (h : A19.nullChart g q p k) :
    ∃ a : Arc, Realizes a g q p k ∧ 0 < a.length ∧
      ∃ e : Extension a, ContDiffOn ℝ 1 e.path (Icc 0 a.length) ∧
        ∀ t ∈ Icc 0 a.length, a.v t ≠ 0 ∧ pair (atPoint g (a.x t)) (a.v t) (a.v t) = 0 := by
  obtain ⟨a,start,len⟩ := null_generator h
  obtain ⟨e⟩ := a.exists_extension
  refine ⟨a,start,len,e,e.regularity,?_⟩
  intro t ht
  rw [← start.1]
  exact e.null_tangent ht

end LocalGenerators
end
end FromAxioms
