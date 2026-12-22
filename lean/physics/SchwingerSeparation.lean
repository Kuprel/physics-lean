import math.SchwingerSeparation
import physics.SchwingerDefect

/-!
# Removing all time coincidences

Approximate a smooth compact test in L¹ by tests with compact support
away from every equal-time plane. The uniform connected bound permits
this approximation even though the derivatives of the cutoffs grow.
-/
namespace Theory.SchwingerSeparation
open Filter Topology Finset MeasureTheory
open BulkDistribution (Plane Test probe Φ)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (δ dpos small)
open scoped ContDiff
noncomputable section

open SchwingerDefect (action connected pairing two)
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

include ht hs in
theorem signal : 0 < action t product := by
  have h := SchwingerDefect.on_tensor ht hs (fun _ => probe)
  have e := tendsto_nhds_unique (SchwingerDefect.converges ht hs product) h
  rw [e,neg_pos]
  simp only [connected,pairing,two,prod_const,card_univ,Fintype.card_fin]
  rw [← sq (Φ ht probe)]
  linarith only [BulkDistribution.nonGaussian ht]
include ht hs in
theorem stable (F : Joint 4) (a : HasCompactSupport ⇑F) :
    Tendsto (fun m => action t (away F a m)) atTop (𝓝 (action t F)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (approximation F a).const_mul (SchwingerDefect.price t)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h
  rw [dist_comm,Real.dist_eq]
  exact SchwingerDefect.continuous_bound ht hs F (away F a m) a
    (a.mul_right (f' := gate m))
include ht hs in
/-- A compact smooth witness on the open set of distinct Euclidean times.
The sign of the connected distribution is opposite to that of action. -/
theorem noncontact : ∃ F : Joint 4, HasCompactSupport ⇑F ∧
    (∀ x ∈ tsupport F, Function.Injective (fun i => (x i).1)) ∧ 0 < action t F := by
  have a : HasCompactSupport ⇑product := compact_probe
  obtain ⟨m,h⟩ := ((stable ht hs product a).eventually (lt_mem_nhds (signal ht hs))).exists
  exact ⟨away product a m,a.mul_right (f' := gate m),support product a m,h⟩

end
end Theory.SchwingerSeparation
