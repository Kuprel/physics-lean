import math.SchwingerMixing
import physics.SchwingerAxioms
import physics.SchwingerSpatial

/-!
# Spatial clustering in the ordered-test Hilbert space

Apply Euclidean clustering in the spatial direction after reflecting the
left joint test. Inserting the empty test identifies the two limits.
Unitarity gives a uniform bound for extending weak convergence from
the total set of test vectors to the whole Hilbert space.
-/
namespace Theory.SchwingerMixing
open Filter Topology
open BulkDistribution (Plane)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint)
open SchwingerBlocks (pair)
open SchwingerFunctions (distribution)
open SchwingerShift (source)
open SchwingerSpace (space insertTest test Index Ω)
open SchwingerSpatial (momentumFlow)
open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem initial (P : source k) (Q : source l) :
    Tendsto (fun r => ⟪insertTest ht hs k P,(momentumFlow ht hs).U r (insertTest ht hs l Q)⟫_ℂ)
      atTop (𝓝 ((distribution ht hs k (reflect P.val) : ℂ) * (distribution ht hs l Q : ℂ))) := by
  conv_rhs => rw [← Complex.ofReal_mul]
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (SchwingerCluster.cluster ht hs exchange (reflect P.val) Q.val)).congr fun r => ?_
  have h := SchwingerSpatial.displaced P Q 0 r
  change pair P.val (SchwingerSpatial.spatial r Q).val PlaneReflection.θ 0 =
    pair (reflect P.val) Q.val id (FreeKernel.act exchange (r,0)) at h
  exact ((congrArg (inner ℂ (insertTest ht hs k P)) (SchwingerSpatial.on_test ht hs r Q)).trans
    ((SchwingerSpace.gram ht hs P (SchwingerSpatial.spatial r Q)).trans
      (congrArg (fun F => (SchwingerFunctions.value t F : ℂ)) h))).symm

theorem cluster (x y : space ht hs) : Mix (momentumFlow ht hs) (Ω ht hs) x y :=
  factor (SchwingerSpace.total ht hs) (momentumFlow ht hs) ⟨0,SchwingerSpace.unit⟩
    (SchwingerSpace.normalized ht hs) (SchwingerSpatial.fixes ht hs)
    (fun i : Index => (distribution ht hs i.1 (reflect i.2.val) : ℂ))
    (fun i : Index => (distribution ht hs i.1 i.2.val : ℂ))
    (fun i j => initial ht hs i.2 j.2) x y

theorem only_vacuum (x : space ht hs) (e : ∀ r, (momentumFlow ht hs).U r x = x) :
    x = ⟪Ω ht hs,x⟫_ℂ • Ω ht hs :=
  fixed_ray (momentumFlow ht hs) (Ω ht hs) (cluster ht hs) x e

theorem spacetime (x y : space ht hs) (u : ℝ) :
    Tendsto (fun r => ⟪x,SchwingerSpatial.translate ht hs (u,r) y⟫_ℂ)
      atTop (𝓝 (⟪x,Ω ht hs⟫_ℂ * ⟪Ω ht hs,y⟫_ℂ)) ∧
    Tendsto (fun r => ⟪x,SchwingerSpatial.translate ht hs (u,r) y⟫_ℂ)
      atBot (𝓝 (⟪x,Ω ht hs⟫_ℂ * ⟪Ω ht hs,y⟫_ℂ)) :=
  both_ends (SchwingerClock.time ht hs) (momentumFlow ht hs) (Ω ht hs)
    (SchwingerClock.fixed ht hs) (cluster ht hs) x y u

end
end Theory.SchwingerMixing
