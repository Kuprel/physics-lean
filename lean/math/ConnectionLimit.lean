import math.DiskConnection

/-!
# The angular one-form from arbitrary integrable plane data

The same rescaling which yields the unit disk gives uniform convergence
of its connection on every half-space bounded away from height zero.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Topology FermiEdge

def vectorKernel (x : ℂ) (y : ℝ) (z : ℂ) : ℂ :=
  (‖z-x‖^2 + y^2)⁻¹ ^ 2 • (x-z)

def vector (f : ℂ → ℝ) (x : ℂ) (y : ℝ) : ℂ :=
  Real.pi⁻¹ • ∫ z : ℂ, f z • vectorKernel x y z

variable {y : ℝ}

theorem vector_bound (x : ℂ) (hy : 0 < y) (z : ℂ) :
    ‖vectorKernel x y z‖ ≤ 1/y^3 := by
  have h : 0 < ‖z-x‖^2 + y^2 := by positivity
  rw [vectorKernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    inv_pow, ← div_eq_inv_mul, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, show y^3 = y * y^2 by ring, ← mul_assoc, sq (‖z-x‖^2 + y^2)]
  exact mul_le_mul (by nlinarith [sq_nonneg (‖z-x‖-y), sq_nonneg y])
    (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg y) h.le

theorem vector_integrable {f : ℂ → ℝ} (hf : Integrable f) (x : ℂ) (hy : 0 < y) :
    Integrable (fun z => f z • vectorKernel x y z) := by
  have h : Continuous (vectorKernel x y) := by
    unfold vectorKernel; fun_prop (disch := intros; positivity)
  apply (hf.norm.mul_const (1/y^3)).mono' (hf.aestronglyMeasurable.smul h.aestronglyMeasurable)
  filter_upwards with z
  change ‖f z • vectorKernel x y z‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (vector_bound x hy z) (norm_nonneg _)

theorem black_vector (x : ℂ) (hy : 0 < y) : vector black x y = connection x y := by
  have e (z : ℂ) : black z • vectorKernel x y z =
      (ball 0 1).indicator (vectorKernel x y) z := by
    by_cases h : z ∈ ball (0:ℂ) 1 <;> simp [black, h]
  simp_rw [vector, e, integral_indicator measurableSet_ball, connection, tested]
  rw [smul_comm (y^2)⁻¹]
  apply congrArg (Real.pi⁻¹ • ·)
  rw [← integral_smul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp only [smul_smul, kernel, vectorKernel]
  congr 1
  field_simp

theorem vector_error {n : ℕ} (hn : n ≠ 0) (x : ℂ) (hy : 0 < y) :
    ‖vector (scaled n) x y - vector black x y‖ ≤ 2 * deficit n * (1/y^3) := by
  have hi := scaled_integrable hn
  have hd : Integrable (fun z => scaled n z - black z) := hi.sub black_integrable
  rw [vector, vector, ← smul_sub, ← integral_sub
    (vector_integrable hi x hy) (vector_integrable black_integrable x hy), norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have h : ‖∫ z, scaled n z • vectorKernel x y z - black z • vectorKernel x y z‖ ≤
      ∫ z, |scaled n z - black z| * (1/y^3) := by
    refine norm_integral_le_of_norm_le (hd.abs.mul_const _) (ae_of_all _ fun z => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (vector_bound x hy z) (abs_nonneg _)
  rw [integral_mul_const, l1_error hn] at h
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr Real.pi_pos).le).trans_eq ?_
  field_simp

theorem vector_limit {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun m p => vector (scaled m) p.1 p.2)
      (fun p => vector black p.1 p.2) atTop (above ε) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have h := (edge_limit.const_mul 2).mul_const (1/ε^3)
  rw [mul_zero, zero_mul] at h
  filter_upwards [eventually_ne_atTop 0, h.eventually (gt_mem_nhds hδ)] with n hn hd
  rintro ⟨x,y⟩ (hy : ε ≤ y)
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((vector_error hn x (hε.trans_le hy)).trans ?_) hd
  have h0 : 0 ≤ deficit n := by rw [deficit_eq]; positivity
  gcongr

end
end Theory.Droplet
