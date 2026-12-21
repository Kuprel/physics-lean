import math.MomentCover
import math.MomentLayers

/-!
# A signed functional on a family of positive unimodal functions

Each row gives a negative interval. Count a minimal cover to
produce a vector in the closed box with negative pairing.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

structure Peaks (K : ι → ι → ℝ) : Prop where
  positive : ∀ i j, 0 < K i j
  peak : ∀ i j, K i j ≤ K i i
  between : ∀ i, ∀ {j k l t}, j ≤ k → k ≤ l → t ≤ K i j → t ≤ K i l → t ≤ K i k

theorem count_sum (A : ι → Finset ι) (S : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ A i, y j) =
      ∑ j, y j * ((S.filter fun i => j ∈ A i).card:ℝ) := by
  have e (i : ι) : (∑ j ∈ A i, y j) = ∑ j, if j ∈ A i then y j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem dual_box [Nonempty ι] {K : ι → ι → ℝ} (p : Peaks K) (y : ι → ℝ)
    (m : 0 < ∑ j, y j) (k : ∀ i, ∑ j, y j*K i j ≤ 0) :
    ∃ z : ι → ℝ, (∀ i, 1 ≤ z i ∧ z i ≤ 2) ∧ ∑ j, y j*z j < 0 := by
  choose a r using fun i => negative_level (p.positive i) m (k i)
  let A := fun i => above (K i) (K i (a i))
  have h : Intervals A := by
    intro i j k l x z e f
    exact mem_filter.mpr ⟨mem_univ _,p.between i x z (mem_filter.mp e).2 (mem_filter.mp f).2⟩
  have c (i) : i ∈ A i := mem_filter.mpr ⟨mem_univ _,p.peak i _⟩
  obtain ⟨S,f⟩ := cover h c
  refine ⟨fun j => ((S.filter fun i => j ∈ A i).card:ℝ),fun j => ?_,?_⟩
  · dsimp only
    exact_mod_cast f j
  have b : S.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact (card_pos.mp (f j).1).mono (filter_subset _ _)
  rw [← count_sum]
  exact sum_neg (fun i _ => r i) b

end
end Theory.MomentApproximation
