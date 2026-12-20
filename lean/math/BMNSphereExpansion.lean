import math.BMNSpherePower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Deriving the quartic term from the exact energy
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def slope (D : Data) (g : ℝ) :=
  D.u^2/2 + D.u*D.v/2 + g*(D.c^2 - D.u*D.w/2)

theorem excess_deriv (D : Data) (g : ℝ) :
    HasDerivAt (excess D g) (slope D g) 0 := by
  have z := hasDerivAt_id' (0:ℝ)
  have d := (z.mul_const D.u).div_const 4
  have a := d.const_sub 1
  have b := d.const_add 1
  have p := (hasDerivAt_const (0:ℝ) D.u).div (a.pow 2) (by norm_num)
  have q := (b.pow 2).const_mul D.v
  have r := ((z.mul ((a.div b (by norm_num)).pow 2)).mul_const (D.c^2))
  have s := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div (b.pow 2) (by norm_num)).mul_const D.w
  apply ((p.add q).add ((r.add s).const_mul g)).congr_deriv
  unfold slope
  norm_num
  ring

theorem correction_deriv (D : Data) (g : ℝ) :
    HasDerivAt (energy D g) (quartic D g) 0 := by
  have d := excess_deriv D g
  have a := (((hasDerivAt_id' (0:ℝ)).mul d).const_add 1).sqrt (by norm_num)
  apply (d.div (a.add_const 1) (by norm_num)).congr_deriv
  unfold excess quartic slope spatial scale
  norm_num
  ring

theorem first_curvature (D : Data) (g : ℝ) :
    Tendsto (fun J : ℝ => J*(energy D g (1/J) - quadraticPart D g))
      atTop (𝓝 (quartic D g)) := by
  have h := (correction_deriv D g).tendsto_slope_zero_right
  simpa [Function.comp_def,at_zero,one_div] using
    h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

theorem from_constraints (D : Data) (g : ℝ) (E d : ℝ → ℝ)
    (h : ∀ᶠ J in atTop, Constraints (D.rescale (1/J)) J (g*J^2) (d J) (E J)) :
    Tendsto (fun J : ℝ => J*(E J-J - quadraticPart D g)) atTop (𝓝 (quartic D g)) := by
  apply (first_curvature D g).congr'
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with J hJ p
  rw [physical_value p hJ]

end
end Theory.PlaneWave.Sphere
