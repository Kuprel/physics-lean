import Mathlib
import math.Irreducible

/-!
# Averaging a wall response over one width

For ordinary readings g, the drop between two consecutive
width-W increments is the sum of W local contrasts. Thus a
large drop gives a local witness at the reciprocal scale.
-/
namespace Theory.WallDifferences
noncomputable section
set_option autoImplicit false

open Finset

def rise (g : ℕ → ℝ) (L i : ℕ) : ℝ := g (i+L)-g i

def cross (g : ℕ → ℝ) (L W i : ℕ) : ℝ := rise g L i-rise g L (i+W)

theorem swap (g : ℕ → ℝ) (L W i : ℕ) : cross g L W i = cross g W L i := by
  unfold cross rise
  rw [show i+W+L = i+L+W by omega]
  ring

theorem total (g : ℕ → ℝ) (W N i : ℕ) :
    ∑ j ∈ range N, rise g W (i+j*W) = rise g (N*W) i := by
  induction N with
  | zero => simp [rise]
  | succ N ih =>
    rw [sum_range_succ,ih]
    simp only [rise,Nat.succ_mul,← Nat.add_assoc]
    ring

theorem across (g : ℕ → ℝ) (L W N i : ℕ) :
    ∑ j ∈ range N, cross g W L (i+j*W) = cross g (N*W) L i := by
  unfold cross
  simp only [sum_sub_distrib,show ∀ j : ℕ, i+j*W+L = i+L+j*W from fun j => by omega,total]

theorem every_step (g : ℕ → ℝ) (L W i : ℕ) :
    ∑ j ∈ range L, cross g 1 W (i+j) = cross g L W i := by
  simpa using across g W 1 L i

theorem score_step {g : ℕ → ℝ} {W : ℕ} (w : 0 < W) {x b : ℝ}
    (high : (W:ℝ)^2*x ≤ 2*cross g W W 0 - b) :
    ∃ i < W, x ≤ 2*(1/(W:ℝ))*cross g 1 W i - (1/(W:ℝ))^2*b := by
  have p : 0 < (W:ℝ) := by exact_mod_cast w
  have e : ∃ i < W, cross g W W 0 ≤ (W:ℝ)*cross g 1 W i := by
    by_contra! bad
    have h := sum_lt_sum_of_nonempty (s := range W) ⟨0,mem_range.mpr w⟩
      (fun i hi => bad i (mem_range.mp hi))
    rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
    have t := every_step g W W 0
    simp only [zero_add] at t
    exact (lt_irrefl _ (by rwa [t] at h))
  obtain ⟨i,u,v⟩ := e
  refine ⟨i,u,?_⟩
  field_simp
  linarith only [high,v]

end
end Theory.WallDifferences
