import math.BMNFullFeedback

/-!
# Every approaching energy has the same finite-charge correction
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Comparison Real Filter Topology
variable {g : ℝ} {n : ℕ} {e : ℕ → ℝ}

def before (g : ℝ) (n : ℕ) := -2*g*(n:ℝ)^2 + g^2*n^4

def after (g : ℝ) (n : ℕ) := -2*g*(n:ℝ)^2 + g^2*n^4/2

theorem bare_rate (g : ℝ) (n : ℕ) :
    Tendsto (fun J : ℕ => J * (bare J g n - leading g n)) atTop (𝓝 (before g n)) := by
  have a := (first_rate n).mul
    (((((first_limit n).add_const ((n:ℝ)^2)).const_mul (g^2)).div_const 4).const_sub g)
  convert a using 2
  · unfold bare leading kinetic
    ring
  · unfold before
    ring

theorem denominator_limit (hg : 0 < g) (hi : Isolated g n)
    (he : Tendsto e atTop (𝓝 (leading g n))) :
    Tendsto (fun J => 1 - feedback J g n (e J)) atTop (𝓝 2) := by
  have a := (feedback_limit hg hi he).const_sub 1
  norm_num at a
  exact a

theorem source_limit (g : ℝ) (n : ℕ) :
    Tendsto (fun J : ℕ => J * spacing J * coupling J g n^2) atTop
      (𝓝 (g^2*(n:ℝ)^4)) := by
  convert spacing_scaled.mul ((coupling_limit g n).pow 2) using 2
  ring

theorem actual_rate (hg : 0 < g) (hi : Isolated g n)
    (he : Tendsto e atTop (𝓝 (leading g n))) (ha : ∀ᶠ J in atTop, Actual J g (e J)) :
    Tendsto (fun J : ℕ => J*(e J - leading g n)) atTop (𝓝 (after g n)) := by
  have a := (bare_rate g n).sub
    ((source_limit g n).div (denominator_limit hg hi he) (by norm_num))
  rw [show before g n-g^2*(n:ℝ)^4/2 = after g n by unfold before after; ring] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*n),regular_eventually hg hi he,
    denominator_nonzero hg hi he,ha] with J hJ hn r d hx
  have q := root_of_level hJ hn r d hx
  unfold scalar at q
  simp only [Pi.div_apply]
  rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add,eq_div_iff d]
  linear_combination -(J:ℝ)*q

def trialPoint (g : ℝ) (n : ℕ) (a : ℝ) (J : ℕ) := leading g n + a/(J:ℝ)

theorem trial_limit (g : ℝ) (n : ℕ) (a : ℝ) :
    Tendsto (trialPoint g n a) atTop (𝓝 (leading g n)) := by
  unfold trialPoint
  simpa only [add_zero] using (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop a
    |>.const_add (leading g n))

theorem trial_sign (hg : 0 < g) (hi : Isolated g n) (a : ℝ) :
    Tendsto (fun J : ℕ => J*scalar J g n (trialPoint g n a J)) atTop
      (𝓝 (2*(a-after g n))) := by
  have d := denominator_limit hg hi (trial_limit g n a)
  have k := (((bare_rate g n).const_sub a).mul d).add (source_limit g n)
  rw [show (a-before g n)*2+g^2*(n:ℝ)^4 = 2*(a-after g n) by unfold before after; ring] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with J hJ
  simp only [scalar,trialPoint]
  field_simp
  ring

end
end Theory.PlaneWave.FullTrace
