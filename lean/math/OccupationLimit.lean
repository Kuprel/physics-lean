import math.EffectProducts
import math.OccupationEffect
import math.VacuumDisk
import math.SingletDynamics

/-!
# Ordered occupation measurements in the vacuum

At rank n use √n times the droplet coordinate. The estimate is
exponential off the unit circle and uniform in the measurement times.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator DenseEffect FermiEdge Filter Topology Real
open scoped InnerProductSpace

theorem binary_disk (z : ℂ) : black z = 0 ∨ black z = 1 := by
  simp only [black, Set.indicator, Pi.one_apply]
  split <;> simp

def diskValue (z : ℂ) : ℂ := ↑(black z)

theorem disk_norm (z : ℂ) : ‖diskValue z‖ ≤ 1 := by
  rcases binary_disk z with h|h <;> simp [diskValue,h]

theorem disk_error (n : ℕ) (z : ℂ) : |scaled n z - black z| ≤ rate (‖z‖^2)^n := by
  have h := scaled_mem n z
  simp only [black, Set.indicator, Metric.mem_ball, dist_zero_right]
  split
  next e =>
    rw [Pi.one_apply, abs_of_nonpos (sub_nonpos.mpr h.2), neg_sub, scaled_eq]
    exact inside n (sq_nonneg _) (by nlinarith [norm_nonneg z])
  next e =>
    rw [sub_zero, abs_of_nonneg h.1, scaled_eq]
    exact outside n (by nlinarith)

def plane (n : ℕ) [NeZero n] (z : ℂ) := matrixOccupation n (√(n:ℝ) • z)
def fermionPlane (n : ℕ) (z : ℂ) := particleOccupation n (√(n:ℝ) • z)
def edgeError (n : ℕ) (z : ℂ) := √(rate (‖z‖^2)^n)

variable (n : ℕ) [NeZero n]

theorem plane_pair (z : ℂ) : ⟪empty n,plane n z (empty n)⟫_ℂ = ↑(scaled n z) :=
  occupation_vacuum _ _

theorem plane_bound (z : ℂ) : ‖plane n z‖ ≤ 1 := (matrix_valid n _).contraction

theorem plane_match (z : ℂ) (x : MatrixSpace n) :
    unitary n (plane n z x) = fermionPlane n z (unitary n x) := occupation_match _ x

theorem plane_variance (z : ℂ) :
    ‖plane n z (empty n) - (scaled n z : ℂ) • empty n‖^2 ≤ scaled n z * (1 - scaled n z) :=
  variance (matrix_valid n _).positive (plane_bound n z) (norm_empty n) (plane_pair n z)

theorem plane_error (z : ℂ) :
    ‖plane n z (empty n) - diskValue z • empty n‖^2 ≤ |scaled n z - black z| :=
  binary (matrix_valid n _).positive (plane_bound n z) (norm_empty n) (plane_pair n z)
    (binary_disk z)

theorem plane_product (w : List (ℝ × ℂ)) :
    ‖product (matrixFlow n) (plane n) (empty n) w - value diskValue w • empty n‖ ≤
      budget (edgeError n) w :=
  product_bound (fixed_empty n) (plane_bound n) disk_norm (fun z =>
    Real.le_sqrt_of_sq_le ((plane_error n z).trans (disk_error n z))) w

theorem plane_exact (w : List (ℝ × ℂ)) :
    unitary n (product (matrixFlow n) (plane n) (empty n) w) =
      product (particleFlow n) (fermionPlane n) (filled n) w := by
  rw [compare_product (unitary n) time (plane_match n), vacuum_map]

theorem plane_factorization (w : List (ℝ × ℂ)) (h : ∀ p ∈ w, ‖p.2‖ ≠ 1) :
    Tendsto (fun m : ℕ => ⟪empty (m+1),
      product (matrixFlow (m+1)) (plane (m+1)) (empty (m+1)) w⟫_ℂ)
      atTop (𝓝 (value diskValue w)) := by
  have hb : Tendsto (fun m : ℕ => budget (edgeError (m+1)) w) atTop (𝓝 0) := by
    apply budget_limit (fun m => edgeError (m+1))
    intro p hp
    have ht : ‖p.2‖^2 ≠ 1 := by
      rcases (h p hp).lt_or_gt with g|g <;> nlinarith [norm_nonneg p.2]
    have u := ((decay (sq_nonneg _) ht).comp (tendsto_add_atTop_nat 1)).sqrt
    rw [Real.sqrt_zero] at u
    exact u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun m => (scalar_error (norm_empty (m+1)) _ _).trans (plane_product _ w)) hb

end
end Theory.Droplet
