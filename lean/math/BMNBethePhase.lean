import math.BMNBetheCharges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Factoring the logarithmic two-body equation without a singularity at zero
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def denom (x w : ℝ) := w * cos x ^ 2 + sin x ^ 2
def base (x w : ℝ) := -sinc x * cos x / denom x w
def changeAngle (x w : ℝ) := x*(w-1)*base x w

/-- d=0 gives the rational scattering factor alone. d=1 adds the AFS phase. -/
def response (d x w : ℝ) :=
  base x w * dslope arctan 0 (changeAngle x w) + d * extra x w

def Branch (J n : ℕ) (d x w : ℝ) :=
  ((J:ℝ)+2)*x = n*π + arctan (tan x / w) + d*dressing x w

variable {x w : ℝ}

theorem denom_pos (hc : 0 < cos x) (hw : 0 < w) : 0 < denom x w := by
  unfold denom
  positivity

theorem angle_identity (hx : x ∈ Ioo (-(π/2)) (π/2)) (hw : 0 < w) :
    arctan (tan x / w) - x = arctan (changeAngle x w) := by
  have h : tan x / w * -tan x < 1 := by
    rw [show tan x / w * -tan x = -(tan x^2 / w) by ring]
    exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) zero_lt_one
  have a := arctan_add h
  rw [arctan_neg,arctan_tan hx.1 hx.2,← sub_eq_add_neg] at a
  rw [a]
  congr 1
  have hc := cos_pos_of_mem_Ioo hx
  have hd := denom_pos hc hw
  rw [div_eq_iff (sub_pos.mpr h).ne',changeAngle,base,tan_eq_sin_div_cos]
  field_simp
  unfold denom
  rw [← sinc_identity x]
  ring

theorem branch_iff (J n : ℕ) (d : ℝ) (hx : x ∈ Ioo (-(π/2)) (π/2)) (hw : 0 < w) :
    Branch J n d x w ↔ ((J:ℝ)+1)*x - n*π = x*(w-1)*response d x w := by
  have k := sub_smul_dslope arctan 0 (changeAngle x w)
  rw [sub_zero,arctan_zero,sub_zero,smul_eq_mul,← angle_identity hx hw,changeAngle] at k
  rw [Branch,response,dressing,changeAngle]
  constructor
  · intro u; linear_combination u - k
  intro u; linear_combination u + k

theorem atan_slope : Continuous (dslope arctan 0) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases h : t = 0
  · rw [h,continuousAt_dslope_same]
    exact differentiableAt_arctan 0
  rw [continuousAt_dslope_of_ne h]
  exact continuous_arctan.continuousAt


theorem response_limit {α : Type*} {l : Filter α} {X W : α → ℝ}
    (d : ℝ) (hx : Tendsto X l (𝓝 x)) (hw : Tendsto W l (𝓝 w))
    (hc : 0 < cos x) (hs : sinc x ≠ 0) (hp : 0 < w) :
    Tendsto (fun i => response d (X i) (W i)) l (𝓝 (response d x w)) := by
  have c := (continuous_cos.tendsto _).comp hx
  have s := (continuous_sin.tendsto _).comp hx
  have a := (continuous_sinc.tendsto _).comp hx
  have b : Tendsto (fun i => base (X i) (W i)) l (𝓝 (base x w)) :=
    (a.neg.mul c).div ((hw.mul (c.pow 2)).add (s.pow 2)) (denom_pos hc hp).ne'
  have u := (atan_slope.tendsto _).comp ((hx.mul (hw.sub_const 1)).mul b)
  have r : Tendsto (fun i => ratio (W i)) l (𝓝 (ratio w)) :=
    (hw.sub_const 1).div (hw.add_const 1) (by positivity)
  exact (b.mul u).add ((((r.const_mul (-2)).div a hs).mul
    (series_limit hx hw hp)).const_mul d)

theorem slope_at_zero : dslope arctan 0 0 = 1 := by
  simp [dslope_same,(hasDerivAt_arctan 0).deriv]

theorem response_flat (d x : ℝ) : response d x 1 = -sinc x * cos x := by
  have h : denom x 1 = 1 := by simp [denom]
  simp [response,base,changeAngle,h,extra,ratio]

theorem response_zero (d : ℝ) (hw : 0 < w) :
    response d 0 w = (-1-d*(w-1))/w := by
  have k : 1+ratio w = 2*w/(w+1) := by unfold ratio; field_simp; ring
  simp only [response,base,changeAngle,extra,denom,zero_mul,slope_at_zero,sinc_zero,
    cos_zero,sin_zero,series_zero hw,k]
  norm_num
  rw [ratio]
  field_simp
  ring

end
end Theory.PlaneWave.Bethe
