import math.SlabDifference
import math.WilsonDiffusion

/-!
# Failure of the slab difference bound for the limiting stress profile

Integrate the gradient for one unit of scaled distance and translate
in odd multiples of twice that distance. At a sufficiently large
base distance the second entry dominates a finite difference of
suitable even order. The order is chosen symbolically.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Real WilsonInvariant.Data

def sample (z : ℝ) (x : ℝ) := shape (x^2*z)

def profile (z : ℝ) (j : ℕ) :=
  2*sample z (4*j+2) - sample z (4*j+1) - sample z (4*j+3)

theorem small_shape {x : ℝ} (p : 0 ≤ x) : |shape x| ≤ 400 * exp (-(2/5)*x) := by
  have y := add_one_le_exp (x/20)
  have w : |1 - 2*x/3 + x^2/15| ≤ 400*(exp (x/20))^2 := by
    have e := pow_le_pow_left₀ (by positivity) y 2
    exact abs_le.mpr ⟨by linarith only [e,p,sq_nonneg x],by linarith only [e,p,sq_nonneg x]⟩
  rw [shape,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right w (exp_pos _).le).trans_eq
  rw [sq,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem small_sample {x z d : ℝ} (p : 0 ≤ z) (q : d ≤ 2/5*x^2) :
    |sample z x| ≤ 400*exp (-d*z) := by
  refine (small_shape (mul_nonneg (sq_nonneg x) p)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right q p]

theorem small_profile {z : ℝ} (p : 0 ≤ z) (j : ℕ) {d : ℝ}
    (q : d ≤ 2/5*(4*(j:ℝ)+1)^2) : |profile z j| ≤ 1600*exp (-d*z) := by
  have a := abs_le.mp (small_sample p q)
  have b := abs_le.mp (small_sample (x:=4*(j:ℝ)+2) p (q.trans (by gcongr; linarith)))
  have c := abs_le.mp (small_sample (x:=4*(j:ℝ)+3) p (q.trans (by gcongr; linarith)))
  unfold profile
  exact abs_le.mpr ⟨by linarith only [a,b,c],by linarith only [a,b,c]⟩

theorem profile_tail {z : ℝ} (p : 0 ≤ z) (j : ℕ) (b : 2 ≤ j) :
    |profile z j| ≤ 1600 * exp (-16*z)^j := by
  rw [← exp_natCast_mul,show (j:ℝ)*(-16*z)=-(16*j)*z by ring]
  apply small_profile p
  have h : 2 ≤ (j:ℝ) := by exact_mod_cast b
  nlinarith only [h,sq_nonneg ((j:ℝ)-2)]

theorem prominent {z : ℝ} (p : 2000 ≤ z) :
    profile z 1 ≤ -(1/2)*exp (-(25/2)*z) := by
  have z₀ : 0 ≤ z := by linarith
  have a : exp (-(25/2)*z) ≤ sample z 5 := by
    unfold sample shape
    rw [show -(5^2*z)/2 = -(25/2)*z by ring]
    exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith)
  have b : 0 ≤ sample z 7 := by
    unfold sample shape
    exact mul_nonneg (by nlinarith) (exp_pos _).le
  have c := (abs_le.mp (small_sample (x:=6) (d:=14) z₀ (by norm_num))).2
  have h : 1600*exp (-14*z) ≤ exp (-(25/2)*z) := by
    have m : (1600:ℝ) ≤ exp (3/2*z) := by linarith only [add_one_le_exp (3/2*z),p]
    refine (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  norm_num [profile]
  simp only [neg_mul] at a c h
  linarith only [a,b,c,h]

end
end Theory.SlabDifference
