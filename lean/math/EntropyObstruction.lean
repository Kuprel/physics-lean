import math.IngletonBound

/-!
# Why submodularity and weak monotonicity do not settle U2

This is a table of numbers, with no claim of a realizing quantum state.
It obeys both families of inequalities, attains the lower bound for
the Ingleton expression and violates the proposed inequality.
-/
namespace Theory.ZhangYeung
open RegisterEntropy UnsolvedTargets
noncomputable section

private def score (a b c d : Bool) : ℤ :=
  if a ≠ b then 3
  else if a then (if c && d then 2 else 4)
  else (if c then 2 else 0) + (if d then 2 else 0)

private def entries (s : Finset (Fin 4)) : ℤ :=
  score (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))

def outerPoint : Profile := fun s => entries s

private theorem sub_check : ∀ a b c d i j k l : Bool,
    score (a || i) (b || j) (c || k) (d || l) +
    score (a && i) (b && j) (c && k) (d && l) ≤ score a b c d + score i j k l := by
  decide

private theorem weak_check : ∀ a b c d i j k l : Bool,
    (a → i) → (b → j) → (c → k) → (d → l) →
    score a b c d - score (!a) (!b) (!c) (!d) ≤
    score i j k l - score (!i) (!j) (!k) (!l) := by
  decide

theorem outer_submodular : Submodular outerPoint := by
  intro s t
  unfold outerPoint
  norm_cast
  simp only [entries, Finset.mem_union, Finset.mem_inter, Bool.decide_or, Bool.decide_and]
  exact sub_check _ _ _ _ _ _ _ _

theorem outer_weak : Monotone (fun s => outerPoint s - outerPoint sᶜ) := by
  intro s t h
  dsimp only [outerPoint]
  norm_cast
  simp only [entries, Finset.mem_compl, decide_not]
  refine weak_check _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
    simpa only [decide_eq_true_eq] using (fun hx => h hx)

theorem sharp :
    outerPoint ∅ = 0 ∧ outerPoint Finset.univ = 2 ∧
    ingleton outerPoint = -2 ∧ slack outerPoint = -2 := by
  norm_num [slack, ingleton, condInfo, info, outerPoint, entries, score, Fin.ext_iff]

/-- Even all submodularity and weak monotonicity tests together are
insufficient. Additional constraints on realizable states are essential. -/
theorem obstruction : ∃ S : Profile, S ∅ = 0 ∧ Submodular S ∧
    Monotone (fun s => S s - S sᶜ) ∧ ¬zhangYeung S := by
  refine ⟨outerPoint,sharp.1,outer_submodular,outer_weak,?_⟩
  rw [criterion,sharp.2.2.2]
  norm_num

end
end Theory.ZhangYeung
