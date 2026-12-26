import Mathlib
import math.Irreducible

/-!
# From increments to leading growth

Successive ratios identify logarithms only up to a constant.
An unbounded denominator removes that ambiguity.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

def step (f : ℕ → ℝ) (n : ℕ) := f (n+1)-f n

theorem below {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, 0 < step f n) :
    ∃ b : ℝ, ∀ᶠ n in atTop, b ≤ f n := by
  obtain ⟨N,p⟩ := eventually_atTop.1 h
  refine ⟨f N,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n m
  induction n,m using Nat.le_induction with
  | base => exact le_rfl
  | succ n b ih => exact ih.trans (sub_pos.mp (p n b)).le

theorem growth {x y : ℕ → ℝ} {c : ℝ}
    (inc : ∀ n, 0 < step x n) (far : Tendsto x atTop atTop)
    (r : Tendsto (fun n => step y n/step x n) atTop (𝓝 c)) :
    Tendsto (fun n => y n/x n) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨fun a p => ?_,fun a p => ?_⟩
  · obtain ⟨z,h,k⟩ := exists_between p
    have e : ∀ᶠ n in atTop, 0 < step (fun i => y i - z*x i) n := by
      filter_upwards [r.eventually (eventually_gt_nhds k)] with n s
      have j := (lt_div_iff₀ (inc n)).mp s
      unfold step at *
      linarith only [j]
    obtain ⟨b,v⟩ := below e
    have l := ((tendsto_const_nhds (x:=b)).div_atTop far).const_add z
    rw [add_zero] at l
    filter_upwards [v,l.eventually (eventually_gt_nhds h),far.eventually (eventually_gt_atTop 0)]
      with n k₁ k₂ k₃
    refine k₂.trans_le ?_
    change z + b/x n ≤ y n/x n
    rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ k₃]
    linarith only [k₁]
  obtain ⟨z,h,k⟩ := exists_between p
  have e : ∀ᶠ n in atTop, 0 < step (fun i => z*x i - y i) n := by
    filter_upwards [r.eventually (eventually_lt_nhds h)] with n s
    have j := (div_lt_iff₀ (inc n)).mp s
    unfold step at *
    linarith only [j]
  obtain ⟨b,v⟩ := below e
  have l := ((tendsto_const_nhds (x:=b)).div_atTop far).const_sub z
  rw [sub_zero] at l
  filter_upwards [v,l.eventually (eventually_lt_nhds k),far.eventually (eventually_gt_atTop 0)]
    with n k₁ k₂ k₃
  refine lt_of_le_of_lt ?_ k₂
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ k₃]
  linarith only [k₁]

end
end Theory.EventGeometry.Entropy
