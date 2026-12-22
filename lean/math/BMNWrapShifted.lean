import math.BMNWrapPoles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two real primitives for a pair of shifted quadratic factors
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {r : ℝ}

def shifted (r c x : ℝ) := (x+c)^2+r^2
def depth (r : ℝ) := 3*r^2+1
def box (r x : ℝ) := 9*x^4+6*(3*r^2-1)*x^2+depth r^2

theorem shifted_pos (hr : 0 < r) (c x : ℝ) : 0 < shifted r c x := by
  unfold shifted
  positivity

theorem depth_pos (r : ℝ) : 0 < depth r := by unfold depth; positivity

theorem arc_deriv (hr : 0 < r) (c x : ℝ) :
    HasDerivAt (fun y => arctan ((y+c)/r)) (r/shifted r c x) x := by
  convert! (((hasDerivAt_id' x).add_const c).div_const r).arctan using 1
  unfold shifted
  field_simp
  ring

theorem arc_limit (hr : 0 < r) (c : ℝ) :
    Tendsto (fun x => arctan ((x+c)/r)) atTop (𝓝 (π/2)) :=
  (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_atTop_add_const_right _ c tendsto_id).atTop_div_const hr)

theorem log_deriv (hr : 0 < r) (c x : ℝ) :
    HasDerivAt (fun y => log (shifted r c y)) (2*(x+c)/shifted r c x) x := by
  simpa only [shifted,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    (((((hasDerivAt_id' x).add_const c).pow 2).add_const (r^2)).log (shifted_pos hr c x).ne')

theorem shift_limit (r c : ℝ) :
    Tendsto (fun x => shifted r c x/x^2) atTop (𝓝 1) := by
  have t := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have a := (((t.const_mul c).const_add 1).pow 2).add ((t.pow 2).const_mul (r^2))
  norm_num at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold shifted
  field_simp

end
end Theory.PlaneWave.Wrapping
