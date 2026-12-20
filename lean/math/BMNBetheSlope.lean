import math.BMNBetheFinite

/-!
# Uniform inequalities for the two-body phase as the momentum varies
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set

def speed (x w : ℝ) := (cos x^2 + w^2*sin x^2)/(w*(w^2*cos x^2+sin x^2))

theorem in_strip {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : x ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by linarith [hx.1,pi_pos],hx.2⟩

theorem positive_sin {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])

theorem positive_tan {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < tan x := by
  rw [tan_eq_sin_div_cos]
  exact div_pos (positive_sin hx) (cos_pos_of_mem_Ioo (in_strip hx))

variable {x w : ℝ}

theorem log_axis_lower (hx : x ∈ Ioo 0 (π/2)) (w : ℝ) :
    -(tan x)^2 ≤ 2*log (axis x w) := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have l := cos_alpha x w
  have a : (cos (alpha x w)/cos x)^2 ≤ 1/cos x^2 := by
    rw [div_pow]
    gcongr
    exact pow_le_one₀ l.le (cos_le_one _)
  have t := log_le_sub_one_of_pos (show 0 < (cos (alpha x w)/cos x)^2 by positivity)
  rw [log_pow,log_div l.ne' c.ne'] at t
  rw [axis,log_div c.ne' l.ne',tan_eq_sin_div_cos]
  have k : 1/cos x^2 - 1 = (sin x/cos x)^2 := by
    field_simp
    linarith [sin_sq_add_cos_sq x]
  norm_num at t
  linarith

theorem speed_split (hx : x ∈ Ioo 0 (π/2)) (hw : 0 < w) :
    speed x w = cos x^2/(w*(w^2*cos x^2+sin x^2)) +
      tan x*(sin (alpha x w) * cos (alpha x w)) := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have k : sin (alpha x w)*cos (alpha x w) =
      tan x/w * (1/(1+(tan x/w)^2)) := by
    rw [alpha,sin_arctan,cos_arctan,div_mul_div_comm,← sq,
      sq_sqrt (by positivity),mul_one,← mul_div_assoc,mul_one]
  rw [speed,k,tan_eq_sin_div_cos]
  field_simp

theorem speed_bound (hx : x ∈ Ioo 0 (π/2)) (hw : 1 ≤ w) :
    speed x w ≤ 1/w + tan x*alpha x w := by
  have p := zero_lt_one.trans_le hw
  have f := (alpha_interval hx hw).1
  have c := cos_alpha x w
  have s : 0 < sin (alpha x w) := positive_sin
    ⟨f,(alpha_interval hx hw).2.trans_lt hx.2⟩
  rw [speed_split hx p]
  apply add_le_add
  · have q := cos_pos_of_mem_Ioo (in_strip hx)
    rw [div_le_div_iff₀ (by positivity) p,one_mul,mul_comm _ w]
    apply mul_le_mul_of_nonneg_left _ p.le
    have t : cos x^2 ≤ w^2*cos x^2 := le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ hw)
    linarith [sq_nonneg (sin x)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right s.le (cos_le_one _)).trans (sin_le f.le)) (positive_tan hx).le

theorem free_slope {J n : ℕ} (hx : x ∈ Ioo 0 (π/2)) (hn : 0 < n) (h : 2*n ≤ J) :
    0 < (J:ℝ)+tan x*(J*x-phaseSize n) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have t := positive_tan hx
  have k := lt_tan (x := π/2-x) (by linarith [hx.2]) (by linarith [hx.1])
  rw [tan_pi_div_two_sub,← one_div,lt_div_iff₀ t] at k
  have b : phaseSize n ≤ J*(π/2) := by
    have a : 2*(n:ℝ) ≤ J := by exact_mod_cast h
    unfold phaseSize
    linear_combination (π/2)*a
  linear_combination (J:ℝ)*k + tan x*b


def bareSlope (x w : ℝ) := 2-speed x w + tan x*(2*x-alpha x w)
def fullSlope (x w : ℝ) :=
  2*w-speed x w + tan x*alpha x w + 2*log (axis x w)/(w*tan x^2)

theorem bare_slope (hx : x ∈ Ioo 0 (π/2)) (hw : 1 ≤ w) :
    1 ≤ bareSlope x w := by
  have b : 1/w ≤ 1 := div_le_self zero_le_one hw
  have t := mul_le_mul_of_nonneg_left (alpha_interval hx hw).2 (positive_tan hx).le
  unfold bareSlope
  linarith [speed_bound hx hw]

theorem full_slope (hx : x ∈ Ioo 0 (π/2)) (hw : 1 ≤ w) :
    0 ≤ fullSlope x w := by
  have p := zero_lt_one.trans_le hw
  have t := positive_tan hx
  have b : 1/w ≤ 1 := div_le_self zero_le_one hw
  have k : -(1/w) ≤ 2*log (axis x w)/(w*tan x^2) := by
    rw [le_div_iff₀ (by positivity),show -(1/w)*(w*tan x^2) = -tan x^2 by field_simp]
    exact log_axis_lower hx w
  unfold fullSlope
  linarith [speed_bound hx hw]

end
end Theory.PlaneWave.Bethe
