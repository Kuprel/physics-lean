import math.LaplaceRiemann
import math.LaplaceTriangle
import math.LaplaceClosure

/-!
# Spatial averaging preserves exponential inequalities

On an interval of length R each lag y occurs with weight 1-y/R.
It is enough to know the inequalities in every finite configuration
of equally spaced points.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Finset

def window (R : ℝ) (f : ℝ → ℝ) := ∫ y in (0:ℝ)..R, (1-y/R)*f y

theorem average_nonneg {f : ℝ → ℝ} (c : Continuous f)
    (b : ∀ (n : ℕ) (d : ℝ), 0 ≤ row (fun i => f (i*d)) n)
    {R : ℝ} (p : 0 < R) : 0 ≤ window R f := by
  have v : 0 ≤ f 0 := by simpa [row] using b 1 0
  apply riemann_nonneg (by fun_prop) p
  intro n q
  have h := triangle_pos (b n (R/n)) (by simpa using v)
  apply le_of_mul_le_mul_left _ q
  rw [mul_zero,Finset.mul_sum]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  field_simp

variable {K : ℝ → ℝ → ℝ}

def Lines (K : ℝ → ℝ → ℝ) :=
  ∀ (n : ℕ) (d : ℝ), Positive (fun t => row (fun i => K t (i*d)) n)

theorem Lines.window (b : Lines K) (c : ∀ t, 0 < t → Continuous (K t))
    {R : ℝ} (p : 0 < R) :
    Positive (fun t => LaplaceTests.window R (K t)) := by
  intro ι s t a u e
  let g (y : ℝ) := ∑ i ∈ s, a i * K (t i) y
  have z : Continuous g := continuous_finsetSum s
    fun i h => continuous_const.mul (c _ (u _ h))
  have w (n : ℕ) (d : ℝ) : 0 ≤ row (fun i => g (i*d)) n := by
    have h := b n d s t a u e
    simp only [row,Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    refine h.trans_eq (Finset.sum_congr rfl fun _ _ => ?_)
    rw [Finset.sum_comm]
  apply (average_nonneg z w p).trans_eq
  simp only [LaplaceTests.window,g,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i h =>
    (show Continuous (fun y => (1 - y/R)*(a i*K (t i) y)) by
      have k := c _ (u i h)
      fun_prop).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ => mul_left_comm _ _ _

theorem Lines.drop (b : Lines K) {h : ℝ} (u : 0 ≤ h) :
    Lines (fun t y => K t y - K (t+h) y) := by
  intro n d
  apply Positive.congr (Positive.drop (b n d) u)
  intro t _
  simp only [row,Finset.sum_sub_distrib]

end
end Theory.LaplaceTests
