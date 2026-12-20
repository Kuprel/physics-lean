import math.BMNUnits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The scaled sine correction, including the second order constant
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def spacing (J : ℕ) := 1 / ((J:ℝ)+1)
def phaseSize (n : ℕ) := (n:ℝ)*π
def shape (J n : ℕ) := sinc (angle J n)
def curvature (J n : ℕ) := (1-shape J n)/spacing J^2

theorem spacing_pos (J : ℕ) : 0 < spacing J := by unfold spacing; positivity

theorem spacing_zero : Tendsto spacing atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)

theorem scaled_angle (J n : ℕ) : angle J n = phaseSize n * spacing J := by
  unfold angle phaseSize spacing
  ring

theorem angle_zero (n : ℕ) : Tendsto (fun J => angle J n) atTop (𝓝 0) := by
  simp_rw [scaled_angle]
  simpa using spacing_zero.const_mul (phaseSize n)

theorem shape_one (n : ℕ) : Tendsto (fun J => shape J n) atTop (𝓝 1) := by
  simpa [Function.comp_def,shape] using
    (continuous_sinc.tendsto 0).comp (angle_zero n)

theorem identity (J n : ℕ) : sin (angle J n) = angle J n * shape J n := by
  by_cases h : angle J n = 0
  · simp [h]
  rw [shape,sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem shape_eq (J n : ℕ) : 1 - shape J n = spacing J^2 * curvature J n := by
  rw [curvature,mul_div_cancel₀ _ (pow_ne_zero _ (spacing_pos J).ne')]

theorem sine_error {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    |1 - sinc x - x^2/6| ≤ x^4/100 := by
  rcases hx.eq_or_lt with rfl|p
  · norm_num
  have a := sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx] at a
  apply le_of_mul_le_mul_left _ p
  rw [sinc_of_ne_zero p.ne',← abs_of_pos p,← abs_mul,abs_of_pos p,
    show x*(1-sin x/x-x^2/6) = -(sin x-(x-x^3/6)) by field_simp; ring,abs_neg]
  exact a.trans_eq (by ring)

theorem curvature_error {J n : ℕ} (h : angle J n ≤ 1) :
    |curvature J n - phaseSize n^2/6| ≤ phaseSize n^4*spacing J^2/100 := by
  have l := sine_error (show 0 ≤ angle J n by unfold angle; positivity) h
  change |1-shape J n-angle J n^2/6| ≤ angle J n^4/100 at l
  rw [shape_eq,scaled_angle] at l
  apply le_of_mul_le_mul_left _ (pow_pos (spacing_pos J) 2)
  rw [← abs_of_pos (pow_pos (spacing_pos J) 2),← abs_mul,abs_of_pos (pow_pos (spacing_pos J) 2),
    show spacing J^2*(curvature J n - phaseSize n^2/6) =
      spacing J^2*curvature J n-(phaseSize n*spacing J)^2/6 by ring]
  exact l.trans_eq (by ring)

theorem curvature_limit (n : ℕ) :
    Tendsto (fun J => curvature J n) atTop (𝓝 (phaseSize n^2/6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun J => phaseSize n^4*spacing J^2/100) atTop (𝓝 0) := by
    simpa using ((spacing_zero.pow 2).const_mul (phaseSize n^4)).div_const 100
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [(angle_zero n).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with J h
  rw [Real.norm_eq_abs]
  exact curvature_error h

end
end Theory.PlaneWave
