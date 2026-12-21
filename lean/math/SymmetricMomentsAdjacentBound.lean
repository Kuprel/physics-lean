import math.SymmetricMomentsAdjacent
import math.SymmetricMomentsThreshold

/-!
# The entire positive log-convex cone becomes compatible at the cutoff
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {M : ℕ → ℝ} {m a b i : ℕ} {s : ℝ}

theorem spread_positive (p : ∀ i, 0 < M i) (m i : ℕ) :
    0 < halfSpread M m i := div_pos (sqrt_pos.mpr (mul_pos (p _) (p _))) (p _)

theorem log_spread (p : ∀ i, 0 < M i) (m i : ℕ) :
    2*log (halfSpread M m i) = pairedLog M m i := by
  have e := mul_pos (p (m-i)) (p (m+i))
  rw [halfSpread,log_div (sqrt_pos.mpr e).ne' (p _).ne',log_sqrt e.le,
    log_mul (p _).ne' (p _).ne',pairedLog]
  ring

theorem adjacent_bound (p : ∀ i, 0 < M i) (q : Adjacent M) (u : 0 < a) (v : a < b) (w : b ≤ m) :
    1 ≤ halfSpread M m a ∧ halfSpread M m a ≤ halfSpread M m b ∧
      halfSpread M m a ≤ halfSpread M m b ^ ((a:ℝ)/b) := by
  have i : (0:ℝ) < a := by exact_mod_cast u
  have j : (a:ℝ) < b := by exact_mod_cast v
  have k := i.trans j
  have h := spread_positive p m a
  have g := spread_positive p m b
  have r : 1 ≤ halfSpread M m a := by
    rw [← Real.log_le_log_iff zero_lt_one h, Real.log_one]
    linarith only [log_spread p m a,pair_nn p q (v.le.trans w)]
  have z : 1 ≤ halfSpread M m b := by
    rw [← Real.log_le_log_iff zero_lt_one g, Real.log_one]
    linarith only [log_spread p m b,pair_nn p q w]
  have x : halfSpread M m a ≤ halfSpread M m b ^ ((a:ℝ)/b) := by
    rw [← Real.log_le_log_iff h (Real.rpow_pos_of_pos g _),Real.log_rpow g]
    have f := pair_average p q v w
    rw [← log_spread p m a,← log_spread p m b] at f
    field_simp
    linarith only [f]
  exact ⟨r,x.trans (Real.rpow_le_self_of_one_le z ((div_le_one k).mpr j.le)),x⟩

theorem adjacent_compatible (p : ∀ i, 0 < M i) (q : Adjacent M) (u : 0 < a) (v : a < b)
    (w : b ≤ m) (l : 0 < s) (h : s < 1) (k : s ≤ cutoff ((a:ℝ)/b) s) :
    nearby a b s (halfSpread M m a ^ 2 / halfSpread M m b ^ 2) (1 / halfSpread M m b ^ 2) := by
  obtain ⟨i,j,o⟩ := adjacent_bound p q u v w
  exact compatible_above (by exact_mod_cast u) (by exact_mod_cast v) l h i j o k

end
end Theory.SymmetricMoments
