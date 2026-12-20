import math.DropletInteger
import math.DropletSeven
import math.DropletSmallLaws

/-!
# Sharp rank thresholds for the positive moment model

All allowed readings are compatible through rank six. At rank seven
a seven-reading obstruction survives independent order gains. Among
tests with at most two readings, rank 26 is the first failure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

theorem pairs {N : ℕ} {s : Finset (ℕ × ℕ)} (hn : 2 ≤ N) (a : allowed N s)
    (h : N < 26) (l : s.card ≤ 2) : fits N s := by
  have ok := List.all_eq_true.mp below26 N (List.mem_range.mpr h)
  apply at_most_two a l
  intro k i q b d
  have g := b (k,q) (by simp)
  have f := b (i,q) (by simp)
  exact order_le (by omega) ok g.2.2.1 g.1 f.2.1 d f.2.2.2 g.2.2.2

theorem solution : UnsolvedTargets.dropletMomentThreshold := by
  refine ⟨?_,⟨seven,legal.1,legal.2.le,no_seven⟩,reversal⟩
  intro N hn s a b
  rcases b with h|h|⟨h,l⟩
  · exact small hn h a
  · exact singleton a h
  exact pairs hn a h l

end
end Theory.Droplet.MomentFit
