import Mathlib
import math.Irreducible

/-!
# A strictly positive column with nonpositive weighted sum has a negative upper level set
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def above (f : ι → ℝ) (t : ℝ) := univ.filter (fun j => t ≤ f j)

variable {f y : ι → ℝ}

omit [Fintype ι] in
theorem layer_aux (S : Finset ι) (p : ∀ i ∈ S, 0 ≤ f i)
    (h : ∀ i ∈ S, 0 ≤ ∑ j ∈ S.filter (fun j => f i ≤ f j), y j) :
    0 ≤ ∑ j ∈ S, y j * f j := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|w
    · simp
    obtain ⟨k,m,u⟩ := exists_min_image S f w
    let R := S.filter (fun j => f k < f j)
    let g := fun j => f j - f k
    have r : R ⊂ S := ssubset_iff_of_subset (filter_subset _ _)
      |>.mpr ⟨k,m,fun hh => (lt_irrefl _ (mem_filter.mp hh).2)⟩
    have e : 0 ≤ ∑ j ∈ R, y j * g j := by
      apply ih R r (fun j hj => sub_nonneg.mpr (mem_filter.mp hj).2.le)
      intro i l
      have z : R.filter (fun j => g i ≤ g j) = S.filter (fun j => f i ≤ f j) := by
        ext j
        simp only [R,g,mem_filter,sub_le_sub_iff_right]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,(mem_filter.mp l).2.trans_le a.2⟩,a.2⟩⟩
      rw [z]
      exact h i (mem_filter.mp l).1
    have a : 0 ≤ ∑ j ∈ S, y j := by
      simpa only [filter_true_of_mem u] using h k m
    have b : (∑ j ∈ R, y j*g j) = ∑ j ∈ S, y j*g j := by
      refine sum_subset r.1 fun j l o => ?_
      have t : f j = f k := le_antisymm
        (not_lt.mp fun k => o (mem_filter.mpr ⟨l,k⟩)) (u _ l)
      simp [g,t]
    rw [b] at e
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul] at e
    exact (mul_nonneg a (p k m)).trans (sub_nonneg.mp e)

theorem negative_level [Nonempty ι] (p : ∀ i, 0 < f i)
    (q : 0 < ∑ j, y j) (k : ∑ j, y j*f j ≤ 0) :
    ∃ i, (∑ j ∈ above f (f i), y j) < 0 := by
  by_contra! h
  obtain ⟨a,_,u⟩ := exists_min_image univ f univ_nonempty
  have r : 0 ≤ ∑ j, y j*(f j-f a) := by
    apply layer_aux univ (f:=fun j => f j-f a) (fun j m => sub_nonneg.mpr (u j m))
    intro i _
    simp only [sub_le_sub_iff_right]
    exact h i
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at r
  exact k.not_gt ((mul_pos q (p a)).trans_le (sub_nonneg.mp r))

end
end Theory.MomentApproximation
