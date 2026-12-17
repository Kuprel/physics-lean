import FromAxioms.SchwingerEnergy
import FromAxioms.SchwingerMixing
import FromAxioms.SchwingerEdge

/-!
# Massive dynamics from the joint Schwinger functions

The same weak interval and state give both the Euclidean axioms and the
completed ordered-test Hilbert space. The continuation here concerns an
arbitrary relative displacement of two blocks. General multitime
boundary values and local Minkowski fields remain separate questions.
-/
namespace FromAxioms.SchwingerReconstruction
open Filter Topology MeasureTheory
open BulkDistribution (Plane)
open SmearFourth (Weak)
open SchwingerFunctions (distribution value)
open SchwingerBlocks (pair)
open SchwingerShift (source)
open SchwingerSpace (space insertTest test Ω H spec)
open SchwingerClock (time)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def SelfAdjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F : HeatGenerator.Flow E) : Prop :=
  IsSelfAdjoint (HeatGenerator.H F)

local notation "U" => SchwingerSpatial.translate ht hs

/-- A cyclic family for the reflection form, its positive-energy
translation representation and the continuation of its matrix elements. -/
structure Dynamics : Prop where
  total : CyclicIsometry.Total (test ht hs)
  normalized : ‖Ω ht hs‖ = 1
  excited : ∃ x : space ht hs, x ≠ 0 ∧ ⟪Ω ht hs,x⟫_ℂ = 0
  zero : ∀ x, U 0 x = x
  add : ∀ a b x, U (a+b) x = U a (U b x)
  strong : ∀ x, Continuous (fun a => U a x)
  invariant : ∀ a, U a (Ω ht hs) = Ω ht hs
  generator : Stone.generator (time ht hs) = H ht hs
  self_adjoint : SelfAdjoint (SchwingerSpace.flow ht hs)
  ground : (Ω ht hs,0) ∈ (H ht hs).graph
  unique : ∀ x, (x,0) ∈ (H ht hs).graph → ∃ c : ℂ, x = c • Ω ht hs
  energy : ∀ {x y : space ht hs}, (x,y) ∈ (H ht hs).graph →
    1/16 * ‖x-⟪Ω ht hs,x⟫_ℂ • Ω ht hs‖^2 ≤ (⟪x,y⟫_ℂ).re
  spectrum : 0 ∈ spec ht hs ∧
    ∀ z ∈ spec ht hs, z = 0 ∨ ∃ r : ℝ, 1/16 ≤ r ∧ z = (r:ℂ)
  cluster : ∀ x y : space ht hs, ∀ u : ℝ,
    Tendsto (fun r => ⟪x,U (u,r) y⟫_ℂ) atTop (𝓝 (⟪x,Ω ht hs⟫_ℂ * ⟪Ω ht hs,y⟫_ℂ)) ∧
    Tendsto (fun r => ⟪x,U (u,r) y⟫_ℂ) atBot (𝓝 (⟪x,Ω ht hs⟫_ℂ * ⟪Ω ht hs,y⟫_ℂ))
  boundary : ∀ x y : space ht hs, ∀ p : SchwingerEdge.Test,
    Tendsto (fun s : ℝ => ∫ a : Plane, p a *
      SchwingerClock.W ht hs x ((SchwingerSpatial.momentumFlow ht hs).U a.2 y)
        ((a.1:ℂ) - s*Complex.I)) (𝓝[>] 0) (𝓝 (SchwingerEdge.functional ht hs x y p))
  continuation : ∀ {k l} (P : source k) (Q : source l) (r : ℝ),
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f HeatBoundary.lower ∧ Continuous f ∧
      (∀ z ∈ HeatBoundary.lower, ‖f z‖ ≤ ‖insertTest ht hs k P‖ * ‖insertTest ht hs l Q‖) ∧
      (∀ s : ℝ, 0 ≤ s → f (-(s:ℂ)*Complex.I) =
        (value t (pair P.val Q.val PlaneReflection.θ (s,r)) : ℂ)) ∧
      ∀ u : ℝ, f u = ⟪insertTest ht hs k P,U (u,r) (insertTest ht hs l Q)⟫_ℂ

theorem dynamics : Dynamics ht hs where
  total := SchwingerSpace.total ht hs
  normalized := SchwingerSpace.normalized ht hs
  excited := ⟨_,SchwingerSpace.excited ht hs⟩
  zero := SchwingerSpatial.zero ht hs
  add := SchwingerSpatial.add ht hs
  strong := SchwingerSpatial.strong ht hs
  invariant := SchwingerSpatial.vacuum ht hs
  generator := SchwingerClock.generator ht hs
  self_adjoint := HeatGenerator.self_adjoint (SchwingerSpace.flow ht hs)
  ground := (SchwingerSpace.gap ht hs).1
  unique := SchwingerSpace.unique ht hs
  energy := SchwingerSpace.energy ht hs
  spectrum := SchwingerEnergy.massive ht hs
  cluster := SchwingerMixing.spacetime ht hs
  boundary := SchwingerEdge.boundary ht hs
  continuation := SchwingerSpatial.continuation ht hs

/-- The state, its ordered-test dynamics and a connected signal on
four strictly separated smooth probes coexist on one weak interval. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
    ∃ hs : 2*t ≤ UniformClustering.radius,
      SchwingerAxioms.Euclidean ht (distribution ht hs) ∧ Dynamics ht hs ∧
      ∃ b : SchwingerBoxes.Split, SchwingerSignal.Signal ht hs b ∧ SchwingerEdge.Detected ht hs b := by
  obtain ⟨ε,p,h⟩ := SchwingerAxioms.construction
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨ht,hs,e,_⟩ := h t q
  obtain ⟨b,s⟩ := SchwingerSignal.nonzero ht hs
  exact ⟨ht,hs,e,dynamics ht hs,b,s,SchwingerEdge.detected ht hs s⟩

end
end FromAxioms.SchwingerReconstruction
