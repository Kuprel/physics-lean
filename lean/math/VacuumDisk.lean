import math.SeaProfile
import math.EdgeIntegral
import math.PolarDisk
import math.HusimiGray

/-!
# The large-rank disk limit of the fermion vacuum

Coordinates are divided by √n so the total area is π. We prove
pointwise convergence off the rim, the exact L¹ error on the whole
plane, and the sharp leading constant after multiplication by √(2n).
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology Real
open MatrixOscillator CompletedFock FermiEdge

def black : ℂ → ℝ := (ball 0 1).indicator 1
def scaled (n : ℕ) (z : ℂ) := vacuumProfile n (√(n:ℝ) • z)

theorem black_mass : (∫ z, black z) = π := by
  rw [black, integral_indicator_one measurableSet_ball]
  simp [Measure.real]

theorem black_integrable : Integrable black := by
  by_contra h
  exact Real.pi_ne_zero (black_mass.symm.trans (integral_undef h))

theorem scaled_eq (n : ℕ) (z : ℂ) :
    scaled n z = occupation n (‖z‖^2) := by
  rw [scaled, vacuum_formula, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

theorem scaled_cont (n : ℕ) : Continuous (scaled n) := by
  simp_rw [funext (scaled_eq n)]
  have := occupation_cont n
  fun_prop

theorem scaled_mem (n : ℕ) (z : ℂ) : scaled n z ∈ Icc (0:ℝ) 1 := by
  rw [scaled_eq]
  exact ⟨nonneg _ (sq_nonneg _), bounded _ (sq_nonneg _)⟩

theorem scaled_limit {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Tendsto (fun n => scaled n z) atTop (𝓝 (black z)) := by
  simp only [scaled_eq, black, Set.indicator, mem_ball, dist_zero_right, Pi.one_apply]
  rcases hz.lt_or_gt with h|h
  · rw [ite_eq_left h]
    exact limit_inside (sq_nonneg _) (by nlinarith [norm_nonneg z])
  · rw [ite_eq_right h.not_gt]
    exact limit_outside (by nlinarith)

theorem scaled_ae : ∀ᵐ z : ℂ, Tendsto (fun n => scaled n z) atTop (𝓝 (black z)) := by
  have h : ∀ᵐ z : ℂ, z ∉ sphere 0 1 := ae_iff.mpr (by
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) 0 1)
  filter_upwards [h] with z hz
  exact scaled_limit (by simpa using hz)

theorem vacuum_norm (n : ℕ) : ‖embed (unitFactor n • sea n)‖ = 1 := by
  rw [map_smul]
  exact norm_filled n

theorem vacuum_gray (n : ℕ) [NeZero n] :
    0 < volume {z | 0 < vacuumProfile n z ∧ vacuumProfile n z < 1} :=
  Husimi.gray ((relative n).smul_mem (unitFactor n) (sea_mem n)).1 (vacuum_norm n)

variable {n : ℕ} (hn : n ≠ 0)
include hn

theorem scaled_mass : (∫ z, scaled n z) = π := by
  rw [show scaled n = fun z => vacuumProfile n (√(n:ℝ) • z) by rfl,
    Measure.integral_comp_smul_of_nonneg _ _ _ (hR := Real.sqrt_nonneg _),
    Complex.finrank_real_complex, Real.sq_sqrt (by positivity), smul_eq_mul,
    vacuumProfile, Husimi.mass, Fintype.card_fin, vacuum_norm, one_pow, mul_one]
  field_simp

theorem scaled_integrable : Integrable (scaled n) := by
  by_contra h
  exact Real.pi_ne_zero ((scaled_mass hn).symm.trans (integral_undef h))

theorem inside_mass : (∫ z in ball (0:ℂ) 1, scaled n z) = π * (1 - deficit n) := by
  simp only [scaled_eq]
  rw [disk_integral (occupation_cont n) (fun t _ => primitive_deriv hn t) zero_le_one,
    one_pow, endpoints]

theorem outside_mass : (∫ z in (ball (0:ℂ) 1)ᶜ, scaled n z) = π * deficit n := by
  have h := integral_add_compl (s := ball (0:ℂ) 1) measurableSet_ball (scaled_integrable hn)
  rw [inside_mass hn, scaled_mass hn] at h
  linarith

theorem l1_error : (∫ z, |scaled n z - black z|) = 2 * π * deficit n := by
  have h (z : ℂ) : |scaled n z - black z| = scaled n z + black z -
      2 * (ball 0 1).indicator (scaled n) z := by
    have b := scaled_mem n z
    by_cases hz : z ∈ ball (0:ℂ) 1
    · rw [black, indicator_of_mem hz, Pi.one_apply, indicator_of_mem hz,
        abs_of_nonpos (sub_nonpos.mpr b.2)]
      ring
    · rw [black, indicator_of_notMem hz, indicator_of_notMem hz, sub_zero, abs_of_nonneg b.1]
      ring
  have hi := scaled_integrable hn
  simp_rw [h]
  have a : Integrable (fun z => scaled n z + black z) := hi.add black_integrable
  rw [integral_sub a ((hi.indicator measurableSet_ball).const_mul _), integral_add hi black_integrable,
    integral_const_mul, integral_indicator measurableSet_ball, inside_mass hn, scaled_mass hn, black_mass]
  ring

omit hn in
theorem sharp_error :
    Tendsto (fun n : ℕ => √(2 * n : ℝ) * (∫ z, |scaled n z - black z|))
      atTop (𝓝 (2 * √π)) := by
  have h := deficit_limit.const_mul (2 * π)
  rw [show 2 * π * (1 / √π) = 2 * √π by
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [l1_error hm]
  ring

end
end Theory.Droplet
