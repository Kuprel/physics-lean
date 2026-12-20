import math.BMNModesTail
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The leading growth in the number of retained pairs
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset

def normSquare (g : ℝ) (n M : ℕ) := ∑ m ∈ range (M+1), mixing g m n ^ 2

theorem norm_rate {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (fun M : ℕ => normSquare g n M / ((M:ℝ)+1)) atTop (𝓝 (tail g n^2)) := by
  have h := ((mixing_limit hg n).pow 2).cesaro.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,normSquare,div_eq_inv_mul] using h

theorem norm_diverges {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (normSquare g n) atTop atTop := by
  have q := (norm_rate hg n).pos_mul_atTop (pow_pos (tail_pos hg n) 2)
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  apply q.congr'
  exact Eventually.of_forall fun m => div_mul_cancel₀ _ (by positivity)

theorem linear_sum (N : ℕ) :
    (∑ m ∈ range N, (m:ℝ))*2 = (N:ℝ)*(N-1) := by
  induction N with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination h

theorem weighted_error (f : ℕ → ℝ) (a : ℝ) {N : ℕ} (h : 0 < N) :
    |(∑ m ∈ range N, (m:ℝ)*f m)/(N:ℝ)^2 - a*(1-1/(N:ℝ))/2| ≤
      (N:ℝ)⁻¹ * ∑ m ∈ range N, |f m-a| := by
  have p : 0 < (N:ℝ) := by exact_mod_cast h
  have eq : a*(1-1/(N:ℝ))/2 = (∑ m ∈ range N, (m:ℝ)*a)/(N:ℝ)^2 := by
    rw [← sum_mul]
    field_simp
    linear_combination -a * linear_sum N
  rw [eq,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (pow_pos p 2),div_le_iff₀
    (pow_pos p 2),show (N:ℝ)⁻¹*(∑ m ∈ range N, |f m-a|)*(N:ℝ)^2 =
      N*(∑ m ∈ range N, |f m-a|) by field_simp,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (abs_nonneg _)

theorem weighted_limit {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N, (m:ℝ)*f m)/(N:ℝ)^2) atTop (𝓝 (a/2)) := by
  have z : Tendsto (fun i => |f i-a|) atTop (𝓝 0) := by simpa using (h.sub_const a).abs
  have r : Tendsto (fun N : ℕ => a*(1-1/(N:ℝ))/2) atTop (𝓝 (a/2)) := by
    have t : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((t.const_sub 1).const_mul a).div_const 2
  have c : Tendsto (fun N : ℕ => (∑ m ∈ range N, (m:ℝ)*f m)/(N:ℝ)^2 - a*(1-1/N)/2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z.cesaro
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact weighted_error f a hN
  simpa using c.add r

end
end Theory.PlaneWave.Modes
