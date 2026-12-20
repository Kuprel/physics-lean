import math.BMNBESKernel
import math.BMNBetheUnit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Fixing the branch of the gamma ratio by Euler's limit formula
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset Bethe
open Complex (I Gamma GammaSeq)

def argument (y : ℝ) := kernel y + 2*y*eulerMascheroniConstant

def partialAngle (y : ℝ) (n : ℕ) :=
  2*(∑ k ∈ range n, piece y k) + 2*y*((harmonic n : ℝ)-log n) +
    2*arctan (y/((n:ℝ)+1))

theorem partialAngle_eq (y : ℝ) (n : ℕ) :
    partialAngle y n = -2*y*log n +
      ∑ k ∈ range (n+1), 2*arctan (y/((k:ℝ)+1)) := by
  simp only [partialAngle,harmonic,Rat.cast_sum,Rat.cast_inv,piece,offset,
    sum_sub_distrib,sum_range_succ,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,
    ← mul_sum]
  push_cast
  ring

theorem partialAngle_limit (y : ℝ) : Tendsto (partialAngle y) atTop (𝓝 (argument y)) := by
  have h : Tendsto (fun n : ℕ => y/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have a := (((pieces y).hasSum.tendsto_sum_nat.const_mul 2).add
    (tendsto_harmonic_sub_log.const_mul (2*y))).add
      ((continuous_arctan.continuousAt.tendsto.comp h).const_mul 2)
  simpa only [arctan_zero,mul_zero,add_zero] using! a

theorem cis_sum (f : ℕ → ℝ) (n : ℕ) :
    cis (∑ k ∈ range n, f k) = ∏ k ∈ range n, cis (f k) := by
  induction n with
  | zero => simp [cis]
  | succ n ih => rw [sum_range_succ,prod_range_succ,cis_add,ih]

theorem gamma_pair (y : ℝ) (m : ℕ) :
    cis (2*arctan (y/((m:ℝ)+1))) =
      (1 + (y:ℂ)*I + m)/(1 - (y:ℂ)*I + m) := by
  rw [atan_factor]
  push_cast
  have a : (m:ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  rw [← mul_div_mul_left _ _ a]
  congr 1 <;> field_simp <;> ring

theorem gamma_power (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (n:ℂ) ^ (1-(y:ℂ)*I) / (n:ℂ) ^ (1+(y:ℂ)*I) = cis (-2*y*log n) := by
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero a,Complex.cpow_def_of_ne_zero a,← Complex.exp_sub,cis]
  congr 1
  push_cast
  ring

theorem gamma_finite (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq (1-(y:ℂ)*I) n / GammaSeq (1+(y:ℂ)*I) n = cis (partialAngle y n) := by
  rw [partialAngle_eq,cis_add,cis_sum]
  simp_rw [gamma_pair]
  rw [prod_div_distrib,← gamma_power _ hn,Complex.GammaSeq,Complex.GammaSeq,div_div_div_comm,
    mul_div_mul_right _ _ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero),
    div_div_eq_mul_div,mul_div_assoc]


theorem argument_cont : Continuous argument :=
  kernel_cont.add ((continuous_const.mul continuous_id).mul continuous_const)

theorem argument_zero : argument 0 = 0 := by simp [argument,kernel_zero]

theorem argument_neg (y : ℝ) : argument (-y) = -argument y := by
  rw [argument,kernel_neg,argument]
  ring

/-- The continuous determination of i log(Γ(1+i y)/Γ(1-i y)) vanishing at 0.
This keeps the phase across turns of the principal logarithm. -/
theorem gamma_ratio (y : ℝ) :
    cis (-argument y) = Gamma (1+(y:ℂ)*I) / Gamma (1-(y:ℂ)*I) := by
  have a := Complex.GammaSeq_tendsto_Gamma (1-(y:ℂ)*I)
  have b := Complex.GammaSeq_tendsto_Gamma (1+(y:ℂ)*I)
  have nz : Gamma (1+(y:ℂ)*I) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)
  have c : Continuous cis := by unfold cis; fun_prop
  have u := (c.tendsto _).comp (partialAngle_limit y)
  have v : cis (argument y) = Gamma (1-(y:ℂ)*I) / Gamma (1+(y:ℂ)*I) :=
    tendsto_nhds_unique u ((a.div b nz).congr'
      ((eventually_ne_atTop 0).mono fun _ hn => gamma_finite y hn))
  rw [cis_neg,v,inv_div]

end
end Theory.PlaneWave.BES
