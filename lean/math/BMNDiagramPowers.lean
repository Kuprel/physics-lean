import math.BMNDiagramShifts

/-!
# Normalized bubbles with nearby indices
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

def bubble (x y e : ℝ) := ratio (1+x*e) (1+y*e) e
def raised (x y e : ℝ) := ratio (2+x*e) (1+y*e) e
def moved (x y e : ℝ) := ratio (2+x*e) (y*e) e

theorem bubble_swap (x y e : ℝ) : bubble x y e = bubble y x e := by
  unfold bubble ratio
  rw [line_swap (1+x*e)]

theorem bubble_cubic (x y : ℝ) (h : 0 < 1+x+y) :
    let s := 1+x+y
    Cubic (bubble x y) (1/s) ((s-1)/s) ((s^2-1)/s)
      (((s-1)*(s+1)^2+coeff x y)/s) :=
  (normalized_cubic x y h).change (ratio_normalized x y h).symm

theorem raised_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), raised x y e =
      -(1+x+y)*(1-(2+x+y)*e)/((1+x)*(1+x*e))*bubble x y e := by
  filter_upwards [self_mem_nhdsWithin,positive_factor (-2-x-y)] with e he hs
  have p : 0 < e := he
  have s : 3-2*e-(1+x*e)-(1+y*e) = 1+(-2-x-y)*e := by ring
  have r : 1-e-(1+x*e) = -((1+x)*e) := by ring
  have t : 1+x*e+(1+y*e)-(2-e)=(1+x+y)*e := by ring
  rw [raised,bubble,show 2+x*e=1+x*e+1 by ring,
    raise_line _ _ _ (by positivity) (by rw [r]; exact neg_ne_zero.mpr (by positivity))
      (by rw [t]; positivity) (by rw [s]; exact hs.ne'),r,t,s]
  congr 1
  field_simp
  ring

theorem moved_eq {x y : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), moved x y e =
      -y*(1-(1+y)*e)/((1+x)*(1+x*e))*bubble x y e := by
  filter_upwards [self_mem_nhdsWithin,positive_factor (-1-y)] with e he hs
  have p : 0 < e := he
  have s : 2-e-(1+y*e) = 1+(-1-y)*e := by ring
  have r : 1-e-(1+x*e) = -((1+x)*e) := by ring
  rw [moved,bubble,show 2+x*e=1+x*e+1 by ring,
    show ratio (1+x*e+1) (y*e) e = ratio (1+x*e+1) (1+y*e-1) e by rw [add_sub_cancel_left],
    move_line _ _ _ (by positivity) (by rw [r]; exact neg_ne_zero.mpr (by positivity))
      (by rw [s]; exact hs.ne'),r,s,add_sub_cancel_left]
  congr 1
  field_simp
  ring

end
end Theory.PlaneWave.Diagram
