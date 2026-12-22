import math.MassAbel
import math.MassScaling

/-!
# Quadratically smoothed counts of invariant mass

The compact energy test is a continuous function of z = exp(−tE)
after factoring out the damping. Its response gives a quadratic
cutoff in squared mass. The same identity works at every scale.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology MassProfile

def clamp (c z : ℝ) := max z (exp (-√c))
def testFn (c z : ℝ) := probe c (-log (clamp c z))/clamp c z
def factor (t : ℝ) := t^6*(log t⁻¹)^2
def quadraticMoment (μ : Measure ℝ) (t c : ℝ) := ∫ x, square c ((t*x)^2) ∂μ

variable {μ : Measure ℝ} {F : ℝ → ℝ} {c t a x : ℝ}

theorem clamp_pos (c z : ℝ) : 0 < clamp c z := (exp_pos _).trans_le (le_max_right _ _)

theorem test_cont (c : ℝ) : Continuous (testFn c) := by
  have k : Continuous (clamp c) := by unfold clamp; fun_prop
  have p := fun z => (clamp_pos c z).ne'
  have h : Continuous (probe c) := by unfold probe; fun_prop
  exact (h.comp (k.log p).neg).div k p

theorem read_test (b : 0 < c) (y : ℝ) : exp (-y)*testFn c (exp (-y)) = probe c y := by
  rcases le_total y (√c) with h|h
  · have k : clamp c (exp (-y)) = exp (-y) := max_eq_left (exp_le_exp.mpr (neg_le_neg h))
    rw [testFn,k,log_exp,neg_neg,mul_div_cancel₀ _ (exp_pos _).ne']
  have k : clamp c (exp (-y)) = exp (-√c) := max_eq_right (exp_le_exp.mpr (neg_le_neg h))
  have q : c ≤ y^2 := by
    have v := pow_le_pow_left₀ (Real.sqrt_nonneg c) h 2
    rwa [Real.sq_sqrt b.le] at v
  rw [testFn,k,log_exp,neg_neg,probe,probe,Real.sq_sqrt b.le,sub_self,Real.sqrt_zero,
    Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr q)]
  ring

end
end Theory.MassUV
