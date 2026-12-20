import math.BMNBESKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A real log Gamma expansion with a summable fourth-order bound
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real Real.BohrMollerup BES Finset

def increment (x : ℝ) (m : ℕ) := x/((m:ℝ)+1) - log (1+x/((m:ℝ)+1))

theorem increment_le {x : ℝ} (h : |x| ≤ 1/2) (m : ℕ) :
    |increment x m-(x^2/2*weight 2 m-x^3/3*weight 3 m)| ≤
      2*x^4*weight 4 m := by
  let y := x/((m:ℝ)+1)
  have p : 0 < (m:ℝ)+1 := by positivity
  have a : |-y| ≤ 1/2 := by
    rw [abs_neg,show y=x/((m:ℝ)+1) from rfl,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have l := abs_log_sub_add_sum_range_le (lt_of_le_of_lt a (by norm_num : (1:ℝ)/2 < 1)) 3
  have z : |-y|^(3+1)/(1-|-y|) ≤ 2*y^4 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-|-y|),show 3+1=4 by rfl,Even.pow_abs (by decide : Even 4),show (-y)^4=y^4 by ring]
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ y^4 by positivity)]
  have s := l.trans z
  norm_num [sum_range_succ,sub_neg_eq_add] at s
  rw [← abs_neg]
  have t (i : ℕ) : y^i=x^i*weight i m := by
    rw [show y=x/((m:ℝ)+1) from rfl,div_pow,weight,mul_one_div]
  rw [show (-y)^3= -(y^3) by ring,t 2,t 3,t 4] at s
  rw [show -(increment x m-(x^2/2*weight 2 m-x^3/3*weight 3 m)) =
    -y+x^2*weight 2 m/2+ -(x^3*weight 3 m)/3+log (1+y) by unfold increment y; ring,mul_assoc]
  exact s

theorem finite_log {x : ℝ} (hx : 0 < 1+x) (n : ℕ) :
    ∑ m ∈ range (n+1), increment x m =
      logGammaSeq (1+x) n - logGammaSeq 1 n +
        x*((harmonic n : ℝ)-log n) + x/((n:ℝ)+1) := by
  have r (m : ℕ) : log (1+x/((m:ℝ)+1)) = log (1+x+m)-log (1+m : ℝ) := by
    rw [← log_div (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1+x+(m:ℝ) ≠ 0) (by positivity),
      show 1+x/((m:ℝ)+1) = (1+x+m)/(1+(m:ℝ)) by rw [add_comm (1:ℝ) m]; field_simp; ring]
  simp only [increment,r,sum_sub_distrib,logGammaSeq,harmonic,Rat.cast_sum,Rat.cast_inv]
  rw [sum_range_succ (f := fun m : ℕ => x/((m:ℝ)+1))]
  push_cast
  simp only [div_eq_mul_inv,← mul_sum]
  ring

theorem increment_limit {x : ℝ} (hx : 0 < 1+x) :
    Tendsto (fun n : ℕ => ∑ m ∈ range (n+1), increment x m) atTop
      (𝓝 (log (Gamma (1+x))+x*eulerMascheroniConstant)) := by
  simp only [finite_log hx]
  have l : Tendsto (fun n : ℕ => x/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have a := (((tendsto_log_gamma hx).sub (tendsto_log_gamma zero_lt_one)).add
    (tendsto_harmonic_sub_log.const_mul x)).add l
  simpa only [Gamma_one,log_one,sub_zero,add_zero] using a

end
end Theory.PlaneWave.Diagram
