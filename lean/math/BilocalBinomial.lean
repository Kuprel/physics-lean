import math.BilocalTower

/-!
# The exact single-mode generating series

The rank enters through D, the dimension of the colour space. The
rising-factorial law sums on the full open disk of the binomial series.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open Polynomial
open scoped Topology

theorem pochhammer {D : ℕ} (d : 0 < D) (k : ℕ) :
    pairFactor (D:ℂ)⁻¹ k = (ascPochhammer ℂ k).eval ((D:ℂ)/2) * (2/(D:ℂ))^k := by
  induction k with
  | zero => simp [pairFactor]
  | succ k h =>
    have e : (D:ℂ) ≠ 0 := by exact_mod_cast d.ne'
    unfold pairFactor at h ⊢
    rw [Finset.prod_range_succ,h,ascPochhammer_succ_right,eval_mul,eval_add,eval_X,
      eval_natCast,pow_succ]
    field_simp

theorem binomial_term {D : ℕ} (d : 0 < D) (z : ℂ) (k : ℕ) :
    pairFactor (D:ℂ)⁻¹ k * z^k / (k.factorial:ℂ) =
      Ring.choose ((D:ℂ)/2+k-1) k * (2/(D:ℂ)*z)^k := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((D:ℂ)/2) k
  rw [nsmul_eq_mul,ascPochhammer_smeval_eq_eval] at h
  rw [pochhammer d,← h,← Ring.multichoose_eq,mul_pow]
  have f : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem generated {D : ℕ} (d : 0 < D) {z : ℂ} (h : ‖2/(D:ℂ)*z‖ < 1) :
    HasSum (fun k : ℕ => pairFactor (D:ℂ)⁻¹ k * z^k / (k.factorial:ℂ))
      (1 / (1-2/(D:ℂ)*z) ^ ((D:ℂ)/2)) := by
  have v : (2/(D:ℂ)*z) ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right]
    exact h
  have s := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((D:ℂ)/2)).hasSum v
  simpa only [binomial_term d,zero_add,add_zero,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using s

end
end Theory.PairRemoval
