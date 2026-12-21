import math.LoopGeometry

/-!
# Rectangles of fixed area at long times

Use a tall time window and a narrow spatial window with fixed area.
The time half-width is at most half of the central time.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

def stretch (T : ℕ) := T/12
def shifted (b : ℝ) (T : ℕ) := (T:ℝ) + b*stretch T

theorem stretch_le (T : ℕ) : 12*stretch T ≤ T := Nat.mul_div_le T 12

theorem stretch_large : Tendsto stretch atTop atTop :=
  fine_div (d:=id) tendsto_id (by decide : 0 < 12)

theorem eventual_size {R : ℕ} (p : 0 < R) : ∀ᶠ T in atTop, Large R T (stretch T) :=
  (stretch_large.eventually (eventually_ge_atTop 12)).mono fun T h => ⟨p,h,stretch_le T⟩

theorem shifted_large {b : ℝ} (u : |b| ≤ 6) : Tendsto (shifted b) atTop atTop := by
  have v : Tendsto (fun T => (stretch T:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp stretch_large
  apply tendsto_atTop_mono _ v
  intro T
  have h : 12*(stretch T:ℝ) ≤ T := by exact_mod_cast stretch_le T
  unfold shifted
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp u).1 (Nat.cast_nonneg (α:=ℝ) (stretch T)),
    Nat.cast_nonneg (α:=ℝ) (stretch T)]

theorem shifted_scale (b : ℝ) :
    Tendsto (fun T => shifted b T/(stretch T:ℝ)) atTop (𝓝 (12+b)) := by
  have u : Tendsto (fun T : ℕ => (T:ℝ)/stretch T) atTop (𝓝 12) := by
    have a := (chunks (show 0 < 12 by decide)).inv₀ (by positivity)
    simp only [inv_div,div_one,Nat.cast_ofNat] at a
    exact a
  refine (u.add_const b).congr' ?_
  filter_upwards [stretch_large.eventually (eventually_gt_atTop 0)] with T h
  unfold shifted
  field_simp

theorem narrow (R : ℕ) (a : ℝ) :
    Tendsto (fun T => (R:ℝ)+a/stretch T) atTop (𝓝 (R:ℝ)) := by
  have u := (tendsto_const_nhds (x:=(R:ℝ))).add
    ((tendsto_const_nhds (x:=a)).div_atTop
      (tendsto_natCast_atTop_atTop.comp stretch_large))
  rw [add_zero] at u
  exact u

end
end Theory.LoopBounds
