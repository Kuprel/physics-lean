import math.UpperVariance
import math.OccupationContinuity

/-!
# The bounded quantum occupation in the half-space

Use the log-height chart (x,s) with y = exp s. Both Hilbert spaces
carry their own operator integral. The finite-rank vacuum has the
previously computed profile. Its vector error from the classical
disk is bounded even where that disk's bulk value is strictly gray.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator DenseEffect Real MeasureTheory Filter Topology FermiEdge
open scoped InnerProductSpace

def classical (p : Place) : ℂ := ↑(upper black p)
def spread (m : ℕ) (p : Place) := √(2 * deficit m / (exp p.2)^2)

theorem classical_norm (p : Place) : ‖classical p‖ ≤ 1 := by
  rw [classical, Complex.norm_real]
  exact upper_le (fun z => by rcases binary_disk z with h|h <;> simp [h]) _

theorem classical_exact (p : Place) :
    classical p = Complex.ofReal (1/2 - delta p.1 (exp p.2) / (2 * gap p.1 (exp p.2))) :=
  congrArg Complex.ofReal (disk_exact p.1 (exp_pos _))

theorem spread_limit (p : Place) : Tendsto (fun m => spread (m+1) p) atTop (𝓝 0) := by
  have h := (((edge_limit.comp (tendsto_add_atTop_nat 1)).const_mul 2).div_const
    ((exp p.2)^2)).sqrt
  rw [mul_zero, zero_div, Real.sqrt_zero] at h
  exact h

variable (n : ℕ) [NeZero n]

def matrixBulk (n : ℕ) [NeZero n] := upper (plane n)
def particleBulk (n : ℕ) := upper (fermionPlane n)

theorem matrixBulk_cont : Continuous (matrixBulk n) := upper_cont (plane_cont n) (plane_bound n)

theorem particleBulk_cont (n : ℕ) : Continuous (particleBulk n) :=
  upper_cont (fermionPlane_cont n) (fun _ => (particle_valid n _).contraction)

theorem matrixBulk_norm (p : Place) : ‖matrixBulk n p‖ ≤ 1 := upper_le (plane_bound n) p

theorem particleBulk_norm (n : ℕ) (p : Place) : ‖particleBulk n p‖ ≤ 1 :=
  upper_le (fun _ => (particle_valid n _).contraction) p

theorem matrixBulk_positive (p : Place) : (matrixBulk n p).IsPositive :=
  extend_positive (plane_cont n) (plane_bound n) (fun _ => (matrix_valid n _).positive)
    _ (exp_pos _)

theorem particleBulk_positive (n : ℕ) (p : Place) : (particleBulk n p).IsPositive :=
  extend_positive (fermionPlane_cont n) (fun _ => (particle_valid n _).contraction)
    (fun _ => (particle_valid n _).positive) _ (exp_pos _)

theorem bulk_match (p : Place) (v : MatrixSpace n) :
    unitary n (matrixBulk n p v) = particleBulk n p (unitary n v) :=
  extend_map (plane_cont n) (plane_bound n) (fermionPlane_cont n)
    (fun _ => (particle_valid n _).contraction) (unitary n) (plane_match n) _ (exp_pos _) v

theorem bulk_pair (p : Place) :
    ⟪empty n,matrixBulk n p (empty n)⟫_ℂ = ↑(upper (scaled n) p) := by
  refine (extend_pair (plane_cont n) (plane_bound n) p.1 (exp_pos p.2)
    (empty n) (empty n)).trans ?_
  simp_rw [plane_pair]
  exact extend_real (scaled n) p.1 (exp p.2)

theorem bulk_square (p : Place) :
    ‖matrixBulk n p (empty n) - classical p • empty n‖^2 ≤ 2 * deficit n / (exp p.2)^2 := by
  have hd : Integrable (fun z => |scaled n z - black z|) :=
    ((scaled_integrable (NeZero.ne n)).sub black_integrable).abs
  have h := extend_error (plane_cont n) (plane_bound n) black_integrable hd
    (plane_error n) p.1 (exp_pos p.2)
  rw [l1_error (NeZero.ne n)] at h
  exact h.trans_eq (by field_simp)

theorem bulk_vector (p : Place) :
    ‖matrixBulk n p (empty n) - classical p • empty n‖ ≤ spread n p :=
  Real.le_sqrt_of_sq_le (bulk_square n p)

theorem bulk_product (w : List (ℝ × Place)) :
    ‖product (matrixFlow n) (matrixBulk n) (empty n) w - value classical w • empty n‖ ≤
      budget (spread n) w :=
  product_bound (fixed_empty n) (matrixBulk_norm n) classical_norm (bulk_vector n) w

theorem bulk_exact (w : List (ℝ × Place)) :
    unitary n (product (matrixFlow n) (matrixBulk n) (empty n) w) =
      product (particleFlow n) (particleBulk n) (filled n) w := by
  rw [compare_product (unitary n) time (bulk_match n), vacuum_map]

theorem bulk_factorization (w : List (ℝ × Place)) :
    Tendsto (fun m : ℕ => ⟪empty (m+1),
      product (matrixFlow (m+1)) (matrixBulk (m+1)) (empty (m+1)) w⟫_ℂ)
      atTop (𝓝 (value classical w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun m => (scalar_error (norm_empty (m+1)) _ _).trans (bulk_product _ w))
    (budget_limit (fun m => spread (m+1)) w (fun p _ => spread_limit p.2))

end
end Theory.Droplet
