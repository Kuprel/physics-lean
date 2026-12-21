import math.PhotonStatisticsStrict
import math.SymmetricMomentsThreshold

/-!
# A strictly log-convex family approaching the optimal error tolerance
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {m a b j : ℕ} {s r δ : ℝ} {P : ℕ → ℝ}

def foldedRatio (r : ℝ) (a : ℕ) := (1+r*r^a)/(1+r)

theorem folded_gt (p : 0 < a) (u : 1 < r) : 1 < foldedRatio r a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,one_lt_div (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (one_lt_pow₀ u p.ne') j]

theorem folded_le (q : a < b) (u : 1 < r) : foldedRatio r a ≤ foldedRatio r b := by
  have j := zero_lt_one.trans u
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.le q.le) j.le)

theorem folded_high (a : ℕ) (u : 1 < r) : foldedRatio r a ≤ r^a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ (n:=a) u.le]

theorem folded_low (u : 1 < r) (a : ℕ) : (1-1/r)*r^a ≤ foldedRatio r a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [j,pow_pos j a]

theorem folded_reject (p : 0 < a) (q : a < b) (y : 0 < s) (z : s ≤ 1)
    (k : cutoff (a/b) s < s) (u : 1 < r) (x : 2 < (s-cutoff (a/b) s)*r) :
    ¬nearby a b s ((foldedRatio r a)^2/(foldedRatio r b)^2) (1/(foldedRatio r b)^2) := by
  have h := zero_lt_one.trans u
  have i : (0:ℝ) < a := by exact_mod_cast p
  have j : (a:ℝ) < b := by exact_mod_cast q
  have o := i.trans j
  have m := folded_gt p u
  have n := folded_le q u
  let K := cutoff (a/b) s
  have hk : 0 < K := by unfold K cutoff; positivity
  have c : 2 < (s-K)*r^a := x.trans_le (mul_le_mul_of_nonneg_left
    (le_self_pow₀ u.le p.ne') (sub_nonneg.mpr k.le))
  have f : (s+K)/2 ≤ s*(1-1/r) := by
    change 2 < (s-K)*r at x
    field_simp
    linarith only [x,z]
  have w : (s+K)/2*r^a ≤ s*foldedRatio r a :=
    (mul_le_mul_of_nonneg_right f (pow_pos h _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (folded_low u a) y.le)
  have e : (foldedRatio r b)^(a/(b:ℝ)) ≤ r^a := by
    have l := Real.rpow_le_rpow ((zero_lt_one.trans m).trans_le n).le
      (folded_high b u) (div_pos i o).le
    rwa [← Real.rpow_natCast_mul h.le,mul_div_cancel₀ _ o.ne',Real.rpow_natCast] at l
  refine rejected_below i j y z m n ?_ ?_
  · change K*(foldedRatio r b)^(a/(b:ℝ))+1/2 < _
    linarith only [c,w,mul_le_mul_of_nonneg_left e hk.le]
  have d : 1 < s*foldedRatio r a := by linarith only [c,w,mul_pos hk (pow_pos h a)]
  have g : s ≤ √s := by rw [Real.le_sqrt y.le y.le]; nlinarith only [y,z]
  exact d.trans_le (mul_le_mul g n (zero_lt_one.trans m).le (Real.sqrt_nonneg _))

end
end Theory.PhotonStatistics
