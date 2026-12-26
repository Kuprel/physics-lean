import Mathlib
import math.Irreducible

/-!
# Joint cumulants of a minimally connected tuple

Use the ordinary set-partition formula with its Möbius weights.
If every nonempty proper subfamily has vanishing moment, only the
one-block term contributes, in arbitrary positive arity.
-/
namespace Theory.HaarGraph
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def joint (m : Finset ι → ℝ) : ℝ :=
  ∑ P : Finpartition (univ : Finset ι),
    ((-1:ℝ) ^ (P.parts.card-1) * (P.parts.card-1).factorial) * ∏ b ∈ P.parts, m b

theorem minimal [Nonempty ι] (m : Finset ι → ℝ)
    (h : ∀ b : Finset ι, b.Nonempty → b ≠ univ → m b = 0) :
    joint m = m univ := by
  have w : (univ : Finset ι) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  let Q := Finpartition.indiscrete w
  have q : Q.parts = {univ} := rfl
  rw [joint,Finset.sum_eq_single_of_mem Q (mem_univ _)]
  · simp [q]
  intro P _ e
  have d : ∃ b ∈ P.parts, b ≠ univ := by
    by_contra! bad
    apply e
    apply Finpartition.ext
    rw [q]
    obtain ⟨a,k⟩ := P.parts_nonempty w
    ext b
    rw [mem_singleton]
    exact ⟨bad b,fun l => (l.trans (bad a k).symm).symm ▸ k⟩
  obtain ⟨b,v,r⟩ := d
  rw [Finset.prod_eq_zero v (h b (P.nonempty_of_mem_parts v) r),mul_zero]

end
end Theory.HaarGraph
