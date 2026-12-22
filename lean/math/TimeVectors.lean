import math.TimeBoundary
import math.TimeGaps

/-!
# Spacetime-smeared vectors of the interacting field

At positive depth the kernel is an ordered product of sharp fields
and complex time evolutions. Its norm boundary exists for all Schwartz
tests, and is a continuous multilinear map into the physical space.
-/
namespace Theory.TimeVectors
open SectionDecay SectionTransport TimeGaps

open MeasureTheory Filter Topology
noncomputable section
variable {k : ℕ} {t : ℝ}

private theorem varying_aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : X → ContinuousMultilinearMap ℝ (fun _ : Fin k => Y) E} {g : X → Fin k → Y} {C : X → ℝ}
    (a : Continuous C) (b : ∀ x, 0 ≤ C x) (h : ∀ x f, ‖M x f‖ ≤ C x * ∏ i, ‖f i‖)
    (c : ∀ f, Continuous (fun x => M x f)) (d : Continuous g) :
    Continuous (fun x => M x (g x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let B (u : X) := C u * Fintype.card (Fin k) *
    max ‖g u‖ ‖g x‖ ^ (Fintype.card (Fin k)-1) * ‖g u - g x‖
  have p : Tendsto B (𝓝 x) (𝓝 0) := by
    have e : Continuous B := by unfold B; fun_prop
    simpa [B] using e.tendsto x
  have e : Tendsto (fun u => M u (g u) - M u (g x)) (𝓝 x) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun u =>
      (M u).toMultilinearMap.norm_image_sub_le_of_bound (b u) (h u) (g u) (g x)) p
  simpa only [ContinuousAt,sub_add_cancel,zero_add] using e.add ((c (g x)).tendsto x)

theorem varying {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : X → Operator k E} {g : X → Profiles k} {C : X → ℝ}
    (a : Continuous C) (b : ∀ x, 0 ≤ C x) (h : ∀ x f, ‖M x f‖ ≤ C x * ∏ i, ‖f i‖)
    (c : ∀ f, Continuous (fun x => M x f)) (d : Continuous g) :
    Continuous (fun x => M x (g x)) :=
  varying_aux (Y := SliceMaps.Spatial) (M := M) (g := g) a b h c d

end
end Theory.TimeVectors
