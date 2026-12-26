import Mathlib
import math.Irreducible

/-!
# Separating the two crossed scalar poles

For a rational integrand with two quadratic denominators integrate
together with its inverted tail. The result extends to equal masses.
-/
namespace Theory.GravityCut
noncomputable section
open Real MeasureTheory Filter Set Topology

def twoPoles (a b c d x : ℝ) :=
  (c+d*x^2)/((x^2+a^2)*(x^2+b^2)) +
  (c*x^2+d)/((1+a^2*x^2)*(1+b^2*x^2))

def singular (a b c d : ℝ) := π*(c+a*b*d)/(2*a*b*(a+b))

def angle (a x : ℝ) := (arctan (x/a) + arctan (a*x))/a

theorem angle_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (angle a) (1/(x^2+a^2) + 1/(1+a^2*x^2)) x := by
  have h := ((((hasDerivAt_id' x).div_const a).arctan).add
    (((hasDerivAt_id' x).const_mul a).arctan)).div_const a
  refine h.congr_deriv ?_
  simp only [mul_pow,div_pow]
  field_simp
  ring

theorem twoPoles_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    Continuous (twoPoles a b c d) := by
  unfold twoPoles
  exact (Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => by positivity)).add
    (Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => by positivity))

theorem distinct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b^2 ≠ a^2) (c d : ℝ) :
    (∫ x in (0:ℝ)..1, twoPoles a b c d x) = singular a b c d := by
  let u := (c-a^2*d)/(b^2-a^2)
  let v := (b^2*d-c)/(b^2-a^2)
  have h₀ := sub_ne_zero.mpr hab
  have hd : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun x => u * angle a x + v * angle b x) (twoPoles a b c d x) x := by
    intro x _
    refine (((angle_deriv ha x).const_mul u).add ((angle_deriv hb x).const_mul v)).congr_deriv ?_
    unfold u v twoPoles
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((twoPoles_cont ha hb c d).intervalIntegrable _ _)]
  simp only [angle,one_div,arctan_inv_of_pos ha,arctan_inv_of_pos hb,zero_div,arctan_zero,
    mul_one,mul_zero,add_zero,sub_add_cancel,sub_zero]
  unfold u v singular
  field_simp
  ring

theorem integral_twoPoles {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    (∫ x in (0:ℝ)..1, twoPoles a b c d x) = singular a b c d := by
  by_cases h : b^2 = a^2
  · have hba : b = a := by nlinarith
    subst b
    have t : Continuous (fun y => ∫ x in (0:ℝ)..1, twoPoles a (a+y^2) c d x) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => twoPoles a (a+y^2) c d x) ?_ _ _
      unfold Function.uncurry twoPoles
      exact (Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => by positivity)).add
        (Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => by positivity))
    have s : Continuous (fun y : ℝ => singular a (a+y^2) c d) :=
      Continuous.div₀ (by fun_prop) (by fun_prop) (fun _ => by positivity)
    have e := tendsto_nhds_unique_of_eventuallyEq (t.continuousWithinAt
        (s := ({0}:Set ℝ)ᶜ) (x := 0)).tendsto s.continuousWithinAt.tendsto (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' := sq_pos_of_ne_zero (show y ≠ 0 from hy)
      exact distinct ha (by positivity) (ne_of_gt (by nlinarith [mul_pos ha hy'])) c d)
    simpa using e
  exact distinct ha hb h c d

end
end Theory.GravityCut
