import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Differentiating a Hilbert space power series in the unit disk

A consecutive-norm recurrence with multipliers tending to one suffices
for absolute convergence, also after termwise differentiation. No
nonvanishing assumption on the coefficients is needed.
-/
namespace Theory.DiskVectors
noncomputable section
set_option autoImplicit false
open Filter Topology Metric
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {v : ℕ → H}

def Ratio (v : ℕ → H) : Prop := ∃ c : ℕ → ℝ,
  Tendsto c atTop (𝓝 1) ∧ ∀ k, ‖v (k+1)‖ = c k * ‖v k‖

def nextCoeff (v : ℕ → H) (k : ℕ) := ((k:ℂ)+1) • v (k+1)

theorem Ratio.next (h : Ratio v) : Ratio (nextCoeff v) := by
  obtain ⟨c,hc,e⟩ := h
  have a : Tendsto (fun k : ℕ => (2 + (k:ℝ)) / (1 + k)) atTop (𝓝 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (2:ℝ) 1 1 (d := 1) one_ne_zero
  refine ⟨fun k => (2 + (k:ℝ)) / (1 + k) * c (k+1), ?_, ?_⟩
  · simpa only [one_mul] using a.mul ((tendsto_add_atTop_iff_nat 1).mpr hc)
  intro k
  have f (m : ℕ) : ‖nextCoeff v m‖ = ((m:ℝ)+1) * ‖v (m+1)‖ := by
    rw [nextCoeff, norm_smul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  rw [f, f, e (k+1), Nat.cast_succ]
  dsimp
  field_simp
  ring

omit [NormedSpace ℂ H] in
theorem Ratio.bound (h : Ratio v) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun k => r ^ k * ‖v k‖ := by
  obtain ⟨c,hc,e⟩ := h
  obtain ⟨t,h₁,h₂⟩ := exists_between hr'
  apply summable_of_ratio_norm_eventually_le h₂
  filter_upwards [(hc.const_mul r).eventually_le_const (show r * 1 < t by simpa)] with k hk
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r^(k+1) * ‖v (k+1)‖ by positivity),
    abs_of_nonneg (show 0 ≤ r^k * ‖v k‖ by positivity)]
  rw [e k, pow_succ]
  calc
    _ = r * c k * (r ^ k * ‖v k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

def vec (v : ℕ → H) (z : ℂ) : H := ∑' k, z ^ k • v k

theorem zero (v : ℕ → H) : vec v 0 = v 0 := by
  rw [vec, tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, zero_smul]), pow_zero, one_smul]

variable [CompleteSpace H]

theorem Ratio.series (h : Ratio v) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z ^ k • v k) (vec v z) := by
  refine (Summable.of_norm_bounded (h.bound (norm_nonneg z) hz) ?_).hasSum
  intro k
  rw [norm_smul, norm_pow]

theorem Ratio.deriv (h : Ratio v) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (vec v) (vec (nextCoeff v) z) z := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hz
  have h₀ : z ∈ ball 0 r := mem_ball_zero_iff.mpr h₁
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun k (w : ℂ) => w ^ (k+1) • v (k+1))
    (g' := fun k w => w ^ k • nextCoeff v k)
    (h.next.bound ((norm_nonneg z).trans h₁.le) h₂)
    isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    (fun k w _ => by
      simpa [nextCoeff, smul_smul, mul_comm] using (hasDerivAt_pow (k+1) w).smul_const (v (k+1)))
    (fun k w hw => by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w)
        (mem_ball_zero_iff.mp hw).le k) (norm_nonneg _))
    h₀ ((summable_nat_add_iff 1).mpr (h.series hz).summable) h₀
  apply (d.const_add (v 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds h₀] with w hw
  simpa only [pow_zero, one_smul, vec] using
    (h.series ((mem_ball_zero_iff.mp hw).trans h₂)).summable.tsum_eq_zero_add

end
end Theory.DiskVectors
