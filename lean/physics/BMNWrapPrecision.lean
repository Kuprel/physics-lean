import physics.BMNWrapTail

/-!
# Rational error bars from a finite list of virtual charges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Finset

theorem twelve :
    -13059880307656324/10^14 < shift ∧ shift < -13059880307656304/10^14 := by
  have a := cutoff (by decide : 1 ≤ 12)
  refine ⟨lt_trans ?_ a.1,lt_trans a.2 ?_⟩
  all_goals
    rw [estimate,finite_sum]
    norm_num [longBound,shortBound,boundary,tip,stair,depth,link,sum_range_succ,BES.weight]

end
end Theory.PlaneWave.Wrapping
