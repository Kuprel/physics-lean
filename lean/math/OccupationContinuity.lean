import math.HusimiPolarization
import math.OccupationLimit

/-!
# Continuity in operator norm on both Hilbert spaces

The local Lipschitz constant in the original coordinates is independent
of rank. In the droplet coordinates the rescaling costs a factor of √n.
-/
namespace Theory
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped InnerProductSpace

namespace DenseEffect
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem dense_bound {j : V → H} (hj : DenseRange j) {T : H →L[ℂ] H}
    {C : ℝ} (hc : 0 ≤ C) (b : ∀ p q, ‖⟪j p,T (j q)⟫_ℂ‖ ≤ C * ‖j p‖ * ‖j q‖) :
    ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hc
  intro x
  refine hj.induction_on x (isClosed_le T.continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro q
  have u (y : H) : ‖⟪y,T (j q)⟫_ℂ‖ ≤ C * ‖y‖ * ‖j q‖ :=
    hj.induction_on y (isClosed_le (continuous_id.inner continuous_const).norm
      ((continuous_const.mul continuous_norm).mul continuous_const)) (fun p => b p q)
  have h := u (T (j q))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm, sq, mul_comm C, mul_assoc] at h
  rcases (norm_nonneg (T (j q))).eq_or_lt with e|e
  · rw [← e]; positivity
  · exact le_of_mul_le_mul_left h e

theorem continuous_field {A : ℂ → H →L[ℂ] H}
    (h : ∀ z w : ℂ, ‖w-z‖ ≤ 1 → ‖A w - A z‖ ≤ 2 * Real.exp 2 * ‖w-z‖) :
    Continuous A := by
  refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have a : Tendsto (fun w => 2 * Real.exp 2 * ‖w-z‖) (𝓝 z) (𝓝 0) := by
    simpa using (show Continuous (fun w => 2 * Real.exp 2 * ‖w-z‖) by fun_prop).tendsto z
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [Metric.closedBall_mem_nhds z zero_lt_one] with w hw
  exact h z w (by simpa [Metric.mem_closedBall,dist_eq_norm] using hw)

end DenseEffect

namespace MatrixOscillator
open DenseEffect

theorem shift_particle (n : ℕ) (z w : ℂ) (hw : ‖w-z‖ ≤ 1) :
    ‖particleOccupation n w - particleOccupation n z‖ ≤ 2 * Real.exp 2 * ‖w-z‖ := by
  refine dense_bound (particle_dense n) (by positivity) fun p q => ?_
  rw [sub_apply, inner_sub_right, particle_read, particle_read]
  have h := Husimi.shift (orbital_mem p).1 (orbital_mem q).1 hw
  rw [orbital_embed, orbital_embed] at h
  exact h

theorem shift_matrix (n : ℕ) [NeZero n] (z w : ℂ) (hw : ‖w-z‖ ≤ 1) :
    ‖matrixOccupation n w - matrixOccupation n z‖ ≤ 2 * Real.exp 2 * ‖w-z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [← (unitary n).norm_map, sub_apply, map_sub,
    occupation_match, occupation_match, ← sub_apply,
    ← (unitary n).norm_map x]
  exact ContinuousLinearMap.le_of_opNorm_le _ (shift_particle n z w hw) _

theorem continuous_particle (n : ℕ) : Continuous (particleOccupation n) :=
  continuous_field (shift_particle n)

theorem continuous_matrix (n : ℕ) [NeZero n] : Continuous (matrixOccupation n) :=
  continuous_field (shift_matrix n)

end MatrixOscillator

namespace Droplet
open MatrixOscillator

theorem plane_cont (n : ℕ) [NeZero n] : Continuous (plane n) :=
  (continuous_matrix n).comp (show Continuous (fun z : ℂ => Real.sqrt n • z) by fun_prop)

theorem fermionPlane_cont (n : ℕ) : Continuous (fermionPlane n) :=
  (continuous_particle n).comp (show Continuous (fun z : ℂ => Real.sqrt n • z) by fun_prop)

end Droplet
end
end Theory
