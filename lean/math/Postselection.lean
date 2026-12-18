import math.FiniteMixtures

/-!
# Keeping the trials with a specified answer

An experiment can be conditioned on an actual recorded outcome of
positive weight. Only its observable probabilities are specified.
Separation then identifies the weighted vector, even at weight zero.
No assumption about unprepared vectors passing every test is used.
-/
namespace Theory.Postselection
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System}
    (D : TestsFor A) (R : TestsFor B)

theorem recognized {x y : B.Space} (h : ∀ f ∈ R.tests, f x = f y) : x = y := by
  obtain ⟨a,ha,b,hb,he⟩ := B.difference (x-y)
  apply sub_eq_zero.mp
  rw [he,sub_eq_zero]
  apply R.separates a ha b hb
  intro f hf
  apply sub_eq_zero.mp
  rw [← map_sub,← he,map_sub,h f hf,sub_self]
end
end Theory.Postselection
