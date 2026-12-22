import math.BMNBESMoments
import math.BMNBESSlope
import math.BMNBESSeries

/-!
# The leading phase weight increases strictly at every positive coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

theorem normalized_scale {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (fun z => normalized (h*z)) (-2*responseSum (h*x)/x) x := by
  convert! (normalized_deriv (mul_pos hh hx)).comp x ((hasDerivAt_id' x).const_mul h) using 1
  field_simp

theorem increment {h k : ℝ} (hh : 0 < h) (hk : h < k) :
    StrictAntiOn (fun z => (k⁻¹*kernel (k*z) - h⁻¹*kernel (h*z))/z) (Ioi 0) := by
  have e (z : ℝ) : (k⁻¹*kernel (k*z)-h⁻¹*kernel (h*z))/z =
      normalized (k*z)-normalized (h*z) := by
    rw [normalized,normalized,div_mul_eq_div_div,div_mul_eq_div_div]
    ring
  simp only [e]
  have a := hh.trans hk
  have d (z : ℝ) (hz : 0 < z) := (normalized_scale a hz).fun_sub (normalized_scale hh hz)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun z hz => (d z hz).continuousAt.continuousWithinAt
  intro z hz
  have p : 0 < z := interior_subset hz
  rw [(d z p).deriv]
  exact sub_neg.mpr (div_lt_div_of_pos_right
    (mul_lt_mul_of_neg_left (response_increasing (mul_pos hh p) (mul_pos a p)
      (mul_lt_mul_of_pos_right hk p)) (by norm_num)) p)

/-- Coefficient of the large-charge crossover, in the coupling h = √λ/(4π). -/
def curve (h : ℝ) := 2*divided h (0,0)

end
end Theory.PlaneWave.BES
