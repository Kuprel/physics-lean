import math.BMNWrapShifted

/-!
# Two real primitives for a pair of shifted quadratic factors
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {r : ℝ}

def center := √(1/3:ℝ)

theorem center_sq : center^2 = 1/3 := sq_sqrt (by norm_num)

theorem center_pos : 0 < center := by unfold center; positivity

theorem box_eq (r x : ℝ) : box r x = 9*shifted r center x*shifted r (-center) x := by
  unfold box depth shifted
  linear_combination (-9*center^2-3+18*x^2-18*r^2)*center_sq

theorem box_pos (hr : 0 < r) (x : ℝ) : 0 < box r x := by
  rw [box_eq]
  exact mul_pos (mul_pos (by norm_num) (shifted_pos hr _ _)) (shifted_pos hr _ _)

theorem arc_primitive (hr : 0 < r) :
    Primitive (fun x => 6*r*(depth r+3*x^2)/box r x) 1 := by
  refine ⟨fun x => arctan ((x+center)/r)+arctan ((x+-center)/r),?_,
    by simp [neg_div,arctan_neg],?_⟩
  · intro x
    convert! (arc_deriv hr center x).add (arc_deriv hr (-center) x) using 1
    dsimp only
    rw [box_eq]
    have s := shifted_pos hr center x
    have t := shifted_pos hr (-center) x
    field_simp
    unfold shifted depth
    linear_combination -18*center_sq
  rw [show π*1=π/2+π/2 by ring]
  exact (arc_limit hr center).add (arc_limit hr (-center))

theorem log_primitive (hr : 0 < r) :
    Primitive (fun x => 12*center*(depth r-3*x^2)/box r x) 0 := by
  refine ⟨fun x => log (shifted r center x)-log (shifted r (-center) x),?_,
    by simp [shifted],?_⟩
  · intro x
    convert! (log_deriv hr center x).sub (log_deriv hr (-center) x) using 1
    dsimp only
    rw [box_eq]
    have s := shifted_pos hr center x
    have t := shifted_pos hr (-center) x
    field_simp
    unfold shifted depth
    linear_combination -36*center*center_sq
  have a := ((shift_limit r center).log one_ne_zero).sub ((shift_limit r (-center)).log one_ne_zero)
  rw [log_one,sub_zero] at a
  rw [mul_zero]
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [log_div (shifted_pos hr _ x).ne' (by positivity),
    log_div (shifted_pos hr _ x).ne' (by positivity),sub_sub_sub_cancel_right]

end
end Theory.PlaneWave.Wrapping
