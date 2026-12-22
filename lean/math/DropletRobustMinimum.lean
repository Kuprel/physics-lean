import math.DropletMinimal

/-!
# The minimal number of readings is unchanged by seven in ten thousand error
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

variable {N n : ℕ} {δ : ℝ} {s : Finset (ℕ × ℕ)}

def excludes (N n : ℕ) (δ : ℝ) :=
  ∃ s, allowed N s ∧ s.card ≤ n ∧ ¬compatible N s δ

theorem rank26 : target 26 6 2 = 259531272/597749 ∧ target 26 5 2 = 342056/789 := by
  norm_num [target,column,Finset.sum_range_succ,Nat.factorial]

end
end Theory.Droplet.MomentFit
