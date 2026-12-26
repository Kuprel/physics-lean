import Mathlib
import math.Irreducible

/-!
# Passing equal positive spatial sums to an integral

For a strictly negative integral, uniform continuity forces a
strictly negative sum on each sufficiently fine uniform partition.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Finset intervalIntegral

theorem riemann_nonneg {f : ℝ → ℝ} (c : Continuous f) {R : ℝ} (p : 0 < R)
    (g : ∀ n : ℕ, 0 < (n:ℝ) → 0 ≤ ∑ i ∈ range n, f (i * (R/n))) :
    0 ≤ ∫ x in (0:ℝ)..R, f x := by
  by_contra! v
  let I := ∫ x in (0:ℝ)..R, f x
  let ε := -I / R / 2
  have e : 0 < ε := half_pos (div_pos (neg_pos.mpr v) p)
  have u := (isCompact_Icc (a := (0:ℝ)) (b := R)).uniformContinuousOn_of_continuous c.continuousOn
  obtain ⟨δ,d,k⟩ := Metric.uniformContinuousOn_iff.mp u ε e
  obtain ⟨n,a⟩ := exists_nat_gt (R/δ)
  have q := (div_pos p d).trans a
  let w := R / n
  let s (i : ℕ) := i*w
  have wp : 0 < w := div_pos p q
  have wn : (n:ℝ)*w = R := mul_div_cancel₀ _ q.ne'
  have small : w < δ := (div_lt_iff₀ q).mpr (by linarith [(div_lt_iff₀ d).mp a])
  have h (i : ℕ) : s (i+1) - s i = w := by
    unfold s
    push_cast
    ring
  have j (i : ℕ) (hi : i < n) :
      w * (f (s i) - ε) ≤ ∫ x in s i..s (i+1), f x := by
    have l : 0 ≤ s i := mul_nonneg (by positivity) wp.le
    have b : s (i+1) ≤ R := (mul_le_mul_of_nonneg_right
      (show ((i+1:ℕ):ℝ) ≤ n by exact_mod_cast hi) wp.le).trans_eq wn
    have t : s i ≤ s (i+1) := sub_nonneg.mp (wp.le.trans_eq (h i).symm)
    have r := integral_mono_on (μ := volume) (f := fun _ => f (s i) - ε)
      (g := f) t intervalIntegrable_const (c.intervalIntegrable _ _) (fun x hx => by
        have z : dist (s i) x < δ := by
          rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact ((sub_le_sub hx.2 (le_refl (s i))).trans_eq (h i)).trans_lt small
        have y := k (s i) ⟨l,t.trans b⟩ x ⟨l.trans hx.1,hx.2.trans b⟩ z
        rw [Real.dist_eq] at y
        linarith only [(abs_lt.mp y).2])
    rwa [intervalIntegral.integral_const,h,smul_eq_mul] at r
  have r := sum_le_sum (s := range n) fun i hi => j i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_integral_adjacent_intervals (fun _ _ => c.intervalIntegrable _ _),
    show s 0 = 0 by simp [s],show s n = R from wn] at r
  have z : w * ((n:ℝ)*ε) = -I/2 := by
    rw [← mul_assoc,mul_comm w,wn]
    unfold ε
    field_simp
  change _ ≤ I at r
  have b : 0 ≤ w * ∑ i ∈ range n, f (s i) := mul_nonneg wp.le (g n q)
  change I < 0 at v
  linarith only [b,r,z,v]

end
end Theory.LaplaceTests
