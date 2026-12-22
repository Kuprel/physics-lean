import math.GaussianRadii

/-!
# The radius and the momentum magnitude of a spherical Gaussian

Use the dimensionless position x = r/s and Fourier variable y = s p/ℏ.
The unitary Fourier transform in these variables is its own inverse
on this real even packet. Both radial laws include the 3D Jacobian.
-/
namespace Theory.GaussianRadii
open MeasureTheory Set Real
open scoped RealInnerProductSpace
noncomputable section

def variance := 3/2 - 4/π

theorem positive : 0 < variance := by
  rw [variance,sub_pos,div_lt_iff₀ pi_pos]
  linarith [pi_gt_three]

theorem spread_eq {s : ℝ} (hs : 0 < s) : spread s = s * √variance := by
  unfold spread
  simp_rw [mul_pow, mul_left_comm (shell _) (s^2)]
  rw [integral_const_mul,second,mean_eq,mul_pow,div_pow,sq_sqrt pi_pos.le,
    show s^2 * (3/2) - s^2 * (2^2/π) = s^2 * variance by unfold variance; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hs.le]

/-- The resolution R is an upper bound on the radial standard deviation. -/
theorem resolution {s h c R : ℝ} (hs : 0 < s) (hh : 0 < h) (hc : 0 < c)
    (hr : spread s ≤ R) :
    spread (h*c/s) * spread s = (3/2 - 4/π) * h*c ∧
    (3/2 - 4/π) * h*c ≤ spread (h*c/s) * R := by
  have e : spread (h*c/s) * spread s = variance * h*c := by
    rw [spread_eq hs,spread_eq (by positivity),mul_mul_mul_comm,← sq,sq_sqrt positive.le]
    field_simp
  exact ⟨e, e.ge.trans (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))⟩

end
end Theory.GaussianRadii
