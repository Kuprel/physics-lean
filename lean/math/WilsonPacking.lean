import Mathlib
import math.Irreducible

/-!
# Absolute sums of exact covers with an optional marked term

Removing the member covering a selected site leaves a smaller
exact cover. Local upper bounds on the total weight at a site give
an estimate independent of the number of sites. All extra exclusions
can be retained by summing over an arbitrary subfamily.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]


def Exact (A : I → Finset X) (D : Finset X) (b : Finset I) : Prop :=
  (∀ i ∈ b, ∀ j ∈ b, i ≠ j → Disjoint (A i) (A j)) ∧ b.biUnion A = D

variable {A : I → Finset X} {D : Finset X} {b : Finset I} {s : Finset (Finset I)}
  {w : I → ℝ} {i : I}

omit [DecidableEq I] in
theorem Exact.within (d : Exact A D b) (h : i ∈ b) : A i ⊆ D := by
  rw [← d.2]
  exact fun _ q => mem_biUnion.mpr ⟨i,h,q⟩

theorem Exact.remove (d : Exact A D b) (h : i ∈ b) :
    Exact A (D \ A i) (b.erase i) := by
  refine ⟨fun j p k q => d.1 j (mem_of_mem_erase p) k (mem_of_mem_erase q),?_⟩
  ext x
  rw [mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨j,u,v⟩
    obtain ⟨z,r⟩ := mem_erase.mp u
    exact ⟨d.within r v,disjoint_left.mp (d.1 j r i h z) v⟩
  rintro ⟨a,c⟩
  rw [← d.2] at a
  obtain ⟨j,p,q⟩ := mem_biUnion.mp a
  exact ⟨j,mem_erase.mpr ⟨fun z => c (z ▸ q),p⟩,q⟩

def rest (s : Finset (Finset I)) (i : I) :=
  (s.filter (i ∈ ·)).image (·.erase i)

omit [DecidableEq X] in
theorem sum_rest (s : Finset (Finset I)) (i : I) (f : Finset I → ℝ) :
    ∑ b ∈ rest s i, f b = ∑ b ∈ s, if i ∈ b then f (b.erase i) else 0 := by
  rw [rest,sum_image,sum_filter]
  intro b p c q h
  have hb := (mem_filter.mp p).2
  have hc := (mem_filter.mp q).2
  change b.erase i = c.erase i at h
  rw [← insert_erase hb,← insert_erase hc,h]

theorem exact_rest (u : ∀ b ∈ s, Exact A D b) (i : I) :
    ∀ b ∈ rest s i, Exact A (D \ A i) b := by
  intro c h
  obtain ⟨b,y,rfl⟩ := mem_image.mp h
  obtain ⟨z,p⟩ := mem_filter.mp y
  exact (u _ z).remove p


omit [DecidableEq X] in
theorem marked_sum (s : Finset (Finset I)) (w v : I → ℝ) :
    (∑ b ∈ s, ∑ i ∈ b, v i * ∏ j ∈ b.erase i, w j) =
      ∑ i ∈ s.biUnion id, v i * ∑ t ∈ rest s i, ∏ j ∈ t, w j := by
  simp_rw [sum_rest,mul_sum]
  rw [sum_comm (s:=s.biUnion id)]
  apply sum_congr rfl
  intro b h
  have e : (s.biUnion id).filter (· ∈ b) = b := by
    ext i
    exact mem_filter.trans ⟨And.right,fun p => ⟨mem_biUnion.mpr ⟨b,h,p⟩,p⟩⟩
  simp only [mul_ite,mul_zero,← sum_filter,e]

omit [DecidableEq I] in
def Paid (A : I → Finset X) (w : I → ℝ) :=
  ∀ (x : X) (s : Finset I), ∑ i ∈ s, (if x ∈ A i then w i else 0) ≤ 1

theorem first_weight (d : Exact A D b) {x : X} (t : x ∈ D) :
    (∏ i ∈ b, w i) =
      ∑ i ∈ b, (if x ∈ A i then w i else 0) * ∏ j ∈ b.erase i, w j := by
  rw [← d.2] at t
  obtain ⟨i,h,k⟩ := mem_biUnion.mp t
  rw [sum_eq_single_of_mem i h]
  · rw [ite_eq_left k,mul_prod_erase _ _ h]
  intro j v c
  rw [ite_eq_right (disjoint_left.mp (d.1 i h j v c.symm) k),zero_mul]


theorem cover_cost (p : ∀ i, (A i).Nonempty) (z : ∀ i, 0 ≤ w i) (q : Paid A w)
    (u : ∀ b ∈ s, Exact A D b) : ∑ b ∈ s, ∏ i ∈ b, w i ≤ 1 := by
  induction D using Finset.strongInductionOn generalizing s with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|⟨x,t⟩
    · have e : s ⊆ {∅} := by
        intro b h
        rw [mem_singleton]
        by_contra f
        obtain ⟨i,a⟩ := nonempty_iff_ne_empty.mpr f
        obtain ⟨y,l⟩ := p i
        exact notMem_empty y ((u b h).within a l)
      apply (sum_le_sum_of_subset_of_nonneg e (fun b _ _ => prod_nonneg (fun i _ => z i))).trans
      simp
    let v (i : I) := if x ∈ A i then w i else 0
    have y : (∑ b ∈ s, ∏ i ∈ b, w i) = ∑ b ∈ s, ∑ i ∈ b, v i * ∏ j ∈ b.erase i, w j :=
      sum_congr rfl fun b h => first_weight (u b h) t
    rw [y,marked_sum]
    apply le_trans _ (q x (s.biUnion id))
    apply sum_le_sum
    intro i h
    by_cases c : x ∈ A i
    · have a : D \ A i ⊂ D := by
        rw [ssubset_iff_of_subset sdiff_subset]
        exact ⟨x,t,fun m => (mem_sdiff.mp m).2 c⟩
      simp only [v,ite_eq_left c]
      exact mul_le_of_le_one_right (z i) (ih _ a (exact_rest u i))
    · simp [v,c]

theorem marked_cost (p : ∀ i, (A i).Nonempty) (z : ∀ i, 0 ≤ w i) (q : Paid A w)
    (u : ∀ b ∈ s, Exact A D b) {v : I → ℝ} (v0 : ∀ i, 0 ≤ v i) :
    (∑ b ∈ s, ∑ i ∈ b, v i * ∏ j ∈ b.erase i, w j) ≤ ∑ i ∈ s.biUnion id, v i := by
  rw [marked_sum]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (v0 i)
    (cover_cost p z q (exact_rest u i))



variable {E : Type*} [NormedAddCommGroup E] {F : Finset I → E}

theorem exact_series (p : ∀ i, (A i).Nonempty) (z : ∀ i, 0 ≤ w i) (q : Paid A w)
    (u : ∀ b, F b ≠ 0 → Exact A D b ∧ ‖F b‖ ≤ ∏ i ∈ b, w i) :
    Summable (fun b => ‖F b‖) ∧ (∑' b, ‖F b‖) ≤ 1 := by
  have e (s : Finset (Finset I)) : ∑ b ∈ s, ‖F b‖ ≤ 1 := by
    let t := s.filter (fun b => F b ≠ 0)
    have m (b) (h : b ∈ t) := u b (mem_filter.mp h).2
    rw [← sum_filter_of_ne (p:=fun b => F b ≠ 0) (fun b _ h => norm_ne_zero_iff.mp h)]
    exact (sum_le_sum (s:=t) (fun b h => (m b h).2)).trans (cover_cost p z q (fun b h => (m b h).1))
  have t := summable_of_sum_le (f:=fun b => ‖F b‖) (fun _ => norm_nonneg _) e
  exact ⟨t,t.tsum_le_of_sum_le e⟩

theorem marked_series (p : ∀ i, (A i).Nonempty) (z : ∀ i, 0 ≤ w i) (q : Paid A w)
    {v : I → ℝ} (v0 : ∀ i, 0 ≤ v i) (r : Summable v)
    (u : ∀ b, F b ≠ 0 → Exact A D b ∧ ‖F b‖ ≤ ∑ i ∈ b, v i * ∏ j ∈ b.erase i, w j) :
    Summable (fun b => ‖F b‖) ∧ (∑' b, ‖F b‖) ≤ ∑' i, v i := by
  have e (s : Finset (Finset I)) : ∑ b ∈ s, ‖F b‖ ≤ ∑' i, v i := by
    let t := s.filter (fun b => F b ≠ 0)
    have m (b) (h : b ∈ t) := u b (mem_filter.mp h).2
    rw [← sum_filter_of_ne (p:=fun b => F b ≠ 0) (fun b _ h => norm_ne_zero_iff.mp h)]
    exact ((sum_le_sum (s:=t) (fun b h => (m b h).2)).trans
      (marked_cost p z q (fun b h => (m b h).1) v0)).trans (r.sum_le_tsum _ (fun i _ => v0 i))
  have t := summable_of_sum_le (f:=fun b => ‖F b‖) (fun _ => norm_nonneg _) e
  exact ⟨t,t.tsum_le_of_sum_le e⟩


end
end Theory.WilsonPacking
