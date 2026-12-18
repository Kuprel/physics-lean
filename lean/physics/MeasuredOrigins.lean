import math.WeightedOrigins
import physics.ReducedLaboratories

/-!
# Centered controls from the measured reference bit

A closed set of actual devices in any finite coordinates suffices.
The centered chart and representation are constructed here. No physical
assumption selects an origin or a presentation of the device group.
-/

namespace Theory.Reconstruction.ReferenceBit
open Set StateCount QuantumTheory ControlOrigins WeightedReachability Axioms
noncomputable section

variable {F : ℕ → System.{0}} (r : ReferenceBit.{0} F)

/-- Keep the same readouts while moving the origin of the probability plane. -/
def recenter (c : r.Reduction) (p : c.plane) : r.Reduction where
  plane := c.plane
  states := (fun x => x - p) '' c.states
  chart := shifted c.chart p
  shape := shift_shape p c.shape
  weight := c.weight
  image := (ProbabilityChart.unit_iff (r.L.tests 2).weight (shifted c.chart p)).mpr
    ((ProbabilityChart.unit_iff (r.L.tests 2).weight c.chart).mp c.image)
  decode := c.decode.comp (AffineEquiv.constVAdd ℝ c.plane p).toAffineMap
  faithful := c.faithful.comp (AffineEquiv.constVAdd ℝ c.plane p).injective
  measured x := (congrArg c.decode (shifted_decode c.chart p x.val
    ((ProbabilityChart.unit_iff (r.L.tests 2).weight c.chart).mp c.image x.val x.property))).trans
    (c.measured x)

theorem centered {O : Family F} (same : observed r.D = O) (closed : ClosedControls.devices (O 2)) :
    ∃ c : r.Reduction, ∃ ρ : (O 2).changesˣ →* (c.plane →L[ℝ] c.plane),
      ClosedControls.actual ⟨r,c⟩ ρ := by
  subst O
  obtain ⟨c⟩ := r.exists_reduction
  have sp : Submodule.span ℝ (observed r.D 2).states = ⊤ := base_spans (r.L.tests 2).weight
  obtain ⟨p,_,fixed⟩ := choose_origin c.chart (observed r.D 2) c.shape sp c.image
  let d := recenter r c p
  refine ⟨d,?_⟩
  exact closed_action d.chart (observed r.D 2) sp d.image d.shape.2 fixed
    (Apart.span_tests _ (r.L.tests 2).separates) closed

end
end Theory.Reconstruction.ReferenceBit
