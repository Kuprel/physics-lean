import math.DropletFourBounds
import math.DropletFourRanks

/-!
# A uniform four-reading obstruction at relative error seven in ten thousand

From rank eight the same four transitions allow a larger error.
All statements allow both gains to be chosen freely.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


theorem four_first : ¬compatible 7 four (7/10000) := by
  refine fails_at (by decide) (by norm_num) (by norm_num) rfl ?_ ?_
  all_goals norm_num [first_ratios.1,first_ratios.2]

theorem four_later {N : ℕ} (hn : 8 ≤ N) : ¬compatible N four (1/1000) := by
  let s : ℝ := 999/1001
  obtain ⟨u,v⟩ := rank_ratio_bounds hn
  have h := inner_pos (show 6 ≤ N by omega)
  have a : 10/3*innerRatio N < 4*s^2*outer N-3*innerRatio N := by
    unfold s
    linarith only [v,h]
  have b : 9/100 < s*outer N := by
    unfold s
    linarith only [u]
  refine fails_at (by omega) (by norm_num) (by norm_num) (s:=s) (by unfold s; norm_num)
    (lt_trans (by positivity) a) ?_
  calc
    _ = 9/100 * (10/3 * innerRatio N)^2 := by ring
    _ < _ := lt_of_lt_of_le (mul_lt_mul_of_pos_right b (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.le 2)
        ((show (0:ℝ) ≤ 9/100 by norm_num).trans b.le))

theorem four_fails {N : ℕ} (hn : 7 ≤ N) {δ : ℝ} (e : δ ≤ 7/10000) :
    ¬compatible N four δ := by
  intro h
  have a := (four_legal (show 6 ≤ N by omega)).1
  rcases hn.eq_or_lt with rfl|u
  · exact four_first (h.mono a e)
  exact four_later u (h.mono a (e.trans (by norm_num)))

theorem four_exact {N : ℕ} (hn : 7 ≤ N) : ¬fits N four :=
  fun h => four_fails hn (by norm_num : (0:ℝ) ≤ 7/10000) (compatible_zero.mpr h)

end
end Theory.Droplet.MomentFit
