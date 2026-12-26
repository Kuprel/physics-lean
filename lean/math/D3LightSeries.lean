import math.D3BareSeries

/-!
# A rank-independent normalization for the centered light mode

The r=q contraction ends in the constant trace N, with squared
norm N². It costs two fewer powers than a positive residual charge.
In particular it contributes to the first correction when q=2.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Finset Filter Topology

def prefactor (q r : ℕ) := (-1:ℝ)^r / r.factorial * (q.descFactorial r:ℝ)^2

def pairs (q r : ℕ) := if r = q then q-1 else r

def residual (q r : ℕ) (t : ℝ) := if r = q then 1 else bareSeries (q-r) t

def contribution (q r : ℕ) (t : ℝ) :=
  prefactor q r * t^(2*pairs q r) * residual q r t

def lightSeries (q : ℕ) (t : ℝ) := ∑ r ∈ range (q+1), contribution q r t

variable {N q r : ℕ}

theorem contribution_eq (hq : 2 ≤ q) (h : q ≤ N) (v : r ≤ q) :
    ((-1:ℝ)^r / ((r.factorial:ℝ) * N^r) * (q.descFactorial r:ℝ)^2 *
      bare N (q-r)) / (N:ℝ)^q = contribution q r (N:ℝ)⁻¹ := by
  have n : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [contribution,prefactor,pairs,residual]
  by_cases e : r = q
  · subst r
    rw [ite_eq_left rfl,ite_eq_left rfl,Nat.sub_self,bare,ite_eq_left rfl,inv_pow,
      show 2*(q-1) = (q-1)+(q-1) by omega,pow_add]
    have a : (N:ℝ)^q = (N:ℝ)^(q-1)*N := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [a]
    field_simp
  rw [ite_eq_right e,ite_eq_right e,← bare_eq (by omega : 0 < q-r) (by omega),inv_pow,
    two_mul,pow_add,show (N:ℝ)^q = (N:ℝ)^(q-r)*N^r by
      rw [← pow_add,Nat.sub_add_cancel v]]
  field_simp

theorem light_eq (hq : 2 ≤ q) (h : q ≤ N) :
    lightWeight N q / (N:ℝ)^q = lightSeries q (N:ℝ)⁻¹ := by
  rw [lightWeight,sum_div,lightSeries]
  exact sum_congr rfl fun _ hr => contribution_eq hq h (Nat.le_of_lt_succ (mem_range.mp hr))

theorem even (q : ℕ) (t : ℝ) : lightSeries q (-t) = lightSeries q t := by
  apply sum_congr rfl
  intro r _
  simp only [contribution,pow_mul,neg_sq,residual,bare_even]

theorem residual_cont (q r : ℕ) : Continuous (residual q r) := by
  unfold residual
  split
  · exact continuous_const
  exact bare_cont _

theorem light_cont (q : ℕ) : Continuous (lightSeries q) := by
  apply continuous_finsetSum
  intro r _
  exact (continuous_const.mul (continuous_id.pow _)).mul (residual_cont _ _)

def reduced (q r : ℕ) (t : ℝ) :=
  prefactor q r * t^(2*(pairs q r-1)) * residual q r t

def lightCorrection (q : ℕ) (t : ℝ) :=
  bareCorrection q t + ∑ r ∈ range q, reduced q (r+1) t

theorem reduced_cont (q r : ℕ) : Continuous (reduced q r) :=
  (continuous_const.mul (continuous_id.pow _)).mul (residual_cont _ _)

theorem correction_cont (q : ℕ) : Continuous (lightCorrection q) :=
  (bare_correction_cont q).add (continuous_finsetSum _ fun _ _ => reduced_cont _ _)

theorem reduce (hq : 2 ≤ q) (r : ℕ) (t : ℝ) :
    contribution q (r+1) t = t^2 * reduced q (r+1) t := by
  have a : 0 < pairs q (r+1) := by unfold pairs; split <;> omega
  have e : 2*pairs q (r+1) = 2 + 2*(pairs q (r+1)-1) := by omega
  rw [contribution,reduced,e,pow_add]
  ring

theorem light_expansion (hq : 2 ≤ q) (t : ℝ) :
    lightSeries q t = q + t^2*lightCorrection q t := by
  have a : contribution q 0 t = bareSeries q t := by
    simp [contribution,prefactor,pairs,residual,show 0 ≠ q by omega]
  rw [lightSeries,sum_range_succ',a,bare_expansion,lightCorrection]
  simp_rw [reduce hq]
  rw [← mul_sum]
  ring

def traceCorrection (q : ℕ) :=
  genusOne q - (q:ℝ)^2*(q-1) + if q = 2 then 2 else 0

theorem light_origin (hq : 2 ≤ q) : lightSeries q 0 = q := by
  simp [light_expansion hq]

theorem correction_origin (hq : 2 ≤ q) : lightCorrection q 0 = traceCorrection q := by
  rw [lightCorrection,bareCorrection,zero_mul,add_zero,traceCorrection]
  by_cases e : q = 2
  · subst q
    norm_num [sum_range_succ,reduced,pairs,prefactor,residual,bare_origin,Nat.descFactorial,
      Nat.factorial,genusOne]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < q))]
  · simp [reduced,pairs,prefactor,residual,e,show 1 ≠ q by omega,bare_origin,
      Nat.cast_sub (by omega : 1 ≤ q)]
    ring
  intro r _ h
  have k : 2*(pairs q (r+1)-1) ≠ 0 := by unfold pairs; split <;> omega
  rw [reduced,zero_pow k,mul_zero,zero_mul]

theorem trace_limit (hq : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (lightWeight N q / (N:ℝ)^q - q)) atTop
      (𝓝 (traceCorrection q)) := by
  rw [← correction_origin hq]
  apply ((correction_cont q).tendsto _ |>.comp spacing_limit).congr'
  filter_upwards [eventually_ge_atTop q] with N hn
  have n : 0 < N := by omega
  simp only [Function.comp_apply,light_eq hq hn,light_expansion hq,add_sub_cancel_left]
  field_simp

end
end Theory.Giant.Sea.FiniteRank
