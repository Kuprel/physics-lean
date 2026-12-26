import math.D3Scan
import math.D3DetectorError

/-!
# A finite-rank error bound for the normalized scan

The two heavy-state norms cancel from the estimate. All heights
here are in oscillator units.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator
open scoped InnerProductSpace

variable {N k q : ℕ} {y : ℝ}

def prediction (N k q : ℕ) (y : ℝ) : ℂ :=
  (gain N k q (q+2) y:ℂ) * extremal N k q / (dressing N q:ℂ)

theorem normalize_error {z : ℂ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : ‖z‖ ≤ a*b) : ‖z / ((b*c:ℝ):ℂ)‖ ≤ a / c := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb hc)]
  rcases hb.eq_or_lt with u|u
  · rw [← u,zero_mul,div_zero]
    exact div_nonneg ha hc
  exact (div_le_div_of_nonneg_right e (mul_nonneg hb hc)).trans (by
    rw [mul_comm a,mul_div_mul_left _ _ u.ne'])

theorem scan_control (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (hy : 0 < y) :
    ‖scan N k q y - prediction N k q y‖ ≤ detectorError q y / Real.sqrt (lightWeight N q) := by
  have hn : 0 < N := by omega
  let : NeZero N := ⟨hn.ne'⟩
  let b := ‖boundary N (k-q) (by omega)‖ * ‖boundary N k h‖
  have m : scan N k q y - prediction N k q y =
      (measured N k q h y - (gain N k q (q+2) y:ℂ) * rawAmplitude N k q) /
        ((b * ‖light N q‖:ℝ):ℂ) := by
    unfold scan prediction extremal b
    simp only [dite_eq_left (show 0 < N ∧ k ≤ N from ⟨hn,h⟩),← giant_boundary,← quantum_light,
      LinearIsometryEquiv.norm_map,signed_three_point h d (by omega : 0 < q),rawAmplitude]
    have p := Complex.ofReal_ne_zero.mpr (positive_dressing u N).ne'
    simp only [div_eq_mul_inv]
    field_simp
  rw [m,← light_norm,Real.sqrt_sq (norm_nonneg _)]
  exact normalize_error (by unfold detectorError; positivity) (by unfold b; positivity)
    (norm_nonneg _) (measured_error h d u hy)

end
end Theory.Giant.Sea
