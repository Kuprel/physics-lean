import math.D3Retention
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Large rank with a fixed or a growing column

At fixed charge the projection weight tends to a partial exponential.
For k growing to infinity with k/N tending to a, the weight tends to
exp(a−1). These limits include charges near the edge of exclusion.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset Filter Topology

variable {k : ℕ → ℕ} {a : ℝ}

theorem scaled_step {N p : ℕ} (h : p ≤ N) (u : 0 < N) (r : ℕ) :
    term N p (r+1) = term N p r * ((1-(p:ℝ)/N)+(1+r:ℝ)/N) / (r+1:ℝ) := by
  have b : (N:ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity : (r+1:ℝ) ≠ 0)]
  apply mul_right_cancel₀ b
  rw [mul_assoc,ratio_step u,Nat.cast_add,Nat.cast_one,Nat.cast_sub h]
  field_simp
  ring

theorem term_limit (h : ∀ᶠ N in atTop, k N ≤ N)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun N => term N (k N) r) atTop (𝓝 ((1-a)^r/r.factorial)) := by
  induction r with
  | zero => simp [term]
  | succ r ih =>
    have small : Tendsto (fun N : ℕ => (1+r:ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have z := (ih.mul ((tendsto_const_nhds (x := (1:ℝ)) |>.sub e).add small)).div_const (r+1:ℝ)
    have d : (1-a)^r / r.factorial * (1-a+0) / (r+1:ℝ) =
        (1-a)^(r+1)/(r+1).factorial := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [d] at z
    apply z.congr'
    filter_upwards [h,eventually_gt_atTop 0] with N hn up
    exact (scaled_step hn up r).symm

theorem fixed (p : ℕ) :
    Tendsto (fun N => retained N p) atTop
      (𝓝 (∑ r ∈ range (p+1), (-1:ℝ)^r / r.factorial)) := by
  have z : Tendsto (fun N : ℕ => (p:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_finsetSum
  intro r _
  simpa [div_eq_mul_inv] using (term_limit (k := fun _ => p)
    (eventually_ge_atTop p) z r).const_mul ((-1:ℝ)^r)

theorem sharp_limit :
    Tendsto (fun N => retained N 3) atTop (𝓝 (1/3)) := by
  convert fixed 3 using 2
  norm_num [sum_range_succ,Nat.factorial]

theorem optimal {b : ℝ} (d : 1/3 < b) (m : ℕ) :
    ∃ N ≥ m, 3 ≤ N ∧ retained N 3 < b := by
  obtain ⟨N,u,v,w⟩ := ((eventually_ge_atTop m).and ((eventually_ge_atTop 3).and
    (sharp_limit.eventually (gt_mem_nhds d)))).exists
  exact ⟨N,u,v,w⟩

theorem dominated {N p r : ℕ} (h : p ≤ N) (d : r ≤ p) :
    term N p r ≤ (1:ℝ)^r / r.factorial := by
  induction r with
  | zero => simp [term]
  | succ r ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,mul_one,mul_comm ((r:ℝ)+1),
      ← div_div]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < r+1)).mpr
      ((term_shrinks d h).trans (ih (by omega)))

def summand (N p r : ℕ) := if r ≤ p then (-1:ℝ)^r * term N p r else 0

theorem series (N p : ℕ) : ∑' r, summand N p r = retained N p := by
  rw [tsum_eq_sum (s := range (p+1))]
  · exact sum_congr rfl fun r hr => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hr))
  intro r hr
  exact ite_eq_right (fun d => hr (mem_range.mpr (Nat.lt_succ_of_le d)))

theorem growing (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N => retained N (k N)) atTop (𝓝 (Real.exp (a-1))) := by
  have point (r : ℕ) : Tendsto (fun N => summand N (k N) r) atTop
      (𝓝 ((a-1)^r/r.factorial)) := by
    have u := (term_limit h e r).const_mul ((-1:ℝ)^r)
    rw [← mul_div_assoc,← mul_pow,neg_one_mul,neg_sub] at u
    exact u.congr' ((g.eventually (eventually_ge_atTop r)).mono fun N d => (ite_eq_left d).symm)
  have t := tendsto_tsum_of_dominated_convergence
    (f := fun N => summand N (k N)) (g := fun r => (a-1)^r/r.factorial)
    (Real.summable_pow_div_factorial 1) point (by
      filter_upwards [h] with N hn r
      rw [summand]
      split_ifs with d
      · simpa [norm_mul,Real.norm_of_nonneg (term_nonneg N (k N) r)] using
          dominated hn d
      rw [norm_zero]
      positivity)
  simpa only [series,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div] using t

theorem maximal : Tendsto (fun N => retained N N) atTop (𝓝 1) := by
  have e : Tendsto (fun N : ℕ => (N:ℝ)/N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N d
    exact (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  simpa using growing (k := fun N => N) (.of_forall fun _ => le_rfl) tendsto_id e

end
end Theory.Giant.Sea
