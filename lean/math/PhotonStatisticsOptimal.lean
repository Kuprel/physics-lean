import math.PhotonStatisticsCutoff

/-!
# The sharp tolerable relative error in closed form
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {a b s δ : ℝ}

def criticalFactor (a b : ℝ) := (2:ℝ)^(-2*(b-a)/(2*b-a))
def critical (a b : ℝ) := (1-criticalFactor a b)/(1+criticalFactor a b)

theorem critical_pos (a b : ℝ) : 0 < criticalFactor a b := Real.rpow_pos_of_pos (by norm_num) _

theorem critical_iff (p : 0 < a) (q : a < b) (z : 0 < s) :
    s ≤ cutoff (a/b) s ↔ s ≤ criticalFactor a b := by
  have h := p.trans q
  have r : 0 < 2*b-a := by linarith only [p,q]
  have t : 0 < (2:ℝ)^(a/b) := by positivity
  have u : 0 < (√s)^(a/b) := by positivity
  rw [← Real.log_le_log_iff z (by unfold cutoff; positivity),
    ← Real.log_le_log_iff z (critical_pos a b),
    criticalFactor,cutoff,log_mul (by positivity) u.ne',log_div t.ne' (by norm_num),
    log_rpow (by norm_num : (0:ℝ) < 2),log_rpow (sqrt_pos.mpr z),
    log_rpow (by norm_num : (0:ℝ) < 2),log_sqrt z.le]
  field_simp
  rw [← neg_div,le_div_iff₀ (by linarith only [r] : (0:ℝ) < b*2-a)]
  constructor <;> intro k <;> linarith only [k]

theorem threshold_iff (p : 0 < a) (q : a < b) (d : 0 ≤ δ) (e : δ < 1) :
    tolerance δ ≤ cutoff (a/b) (tolerance δ) ↔ critical a b ≤ δ := by
  have h : 0 < tolerance δ := div_pos (sub_pos.mpr e) (by positivity)
  have t := critical_pos a b
  rw [critical_iff p q h,critical,tolerance,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro k <;> linarith only [k]

theorem optimal {m a b : ℕ} (i : 0 < a) (j : a < b) (k : b < m)
    (p : 0 ≤ δ) (q : δ < 1) :
    (∀ P, HasSum P 1 → (∀ n, 0 < P n) → Adjacent (data P) → explains P m a b δ) ↔
      critical a b ≤ δ := by
  rw [sharp_tolerance i j k p q,threshold_iff (by exact_mod_cast i) (by exact_mod_cast j) p q]

theorem strict_example {m a b : ℕ} (i : 0 < a) (j : a < b) (k : b < m)
    (p : 0 ≤ δ) (q : δ < 1) (d : δ < critical a b) :
    ∃ P, HasSum P 1 ∧ (∀ n, 0 < P n) ∧ strict P ∧ ¬explains P m a b δ :=
  defeats i j k p q (lt_of_not_ge fun w =>
    d.not_ge ((threshold_iff (by exact_mod_cast i) (by exact_mod_cast j) p q).mp w))

end
end Theory.PhotonStatistics
