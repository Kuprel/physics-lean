import math.JacobiBounds

/-!
# From the two fundamental solutions to the first cost

The first cost has quadratic coefficient 1-K(0). The second cost
provides a clock for this expansion through its difference with the
first cost. All estimates hold on the full launch interval.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

variable {h t : ℝ} (a : Run h)

theorem cubic_A (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.A t-1+a.K 0*t^2/2| ≤ 2*t^3 := by
  let F := fun s => a.A s + a.K 0*s^2/2
  let V := fun s => a.v s + a.K 0*s
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (V s) s := by
    apply ((a.motion s (sub hs)).1.fun_add
      (((hasDerivAt_pow 2 s).const_mul (a.K 0)).div_const 2)).congr_deriv
    norm_num [V]
    ring
  have k (s : ℝ) (hs : s ∈ Icc 0 t) : ∃ c, HasDerivAt V c s ∧ |c| ≤ 2*t := by
    have r := (a.motion s (sub hs)).2.2.1.fun_add ((hasDerivAt_id' s).const_mul (a.K 0))
    refine ⟨_,r,?_⟩
    have w := a.variation 0 ⟨le_rfl,by positivity⟩ s (sub hs)
    rw [zero_sub,abs_neg,abs_of_nonneg hs.1] at w
    rw [mul_one,show -a.K s*a.A s+a.K 0 = (a.K 0-a.K s) + -a.K s*(a.A s-1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add w
      ((accel a (sub hs) _).trans (first_A a hh hi (sub hs)))).trans ?_)
    have u : s ≤ 1/2 := by linarith [(sub hs).2]
    nlinarith [hs.1,hs.2]
  have b := linear_error ht.1 (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht.1) e k
  simp only [F,V,a.start.1,a.start.2.2.1,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero,sub_zero] at b
  rw [show a.A t-1+a.K 0*t^2/2 = a.A t+a.K 0*t^2/2-1 by ring]
  exact b.trans_eq (by ring)

theorem cubic_B (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.B t-t| ≤ 2*t^3 := by
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht.1)
    (fun x hx => (a.motion x (sub hx)).2.1) (fun x hx =>
      ⟨_,(a.motion x (sub hx)).2.2.2,((accel a (sub hx) _).trans
        (first_B a hh hi (sub hx))).trans (by linarith [hx.2])⟩)
  rw [a.start.2.1,a.start.2.2.2,sub_zero,mul_one] at e
  simpa only [show 2*t*t^2 = 2*t^3 by ring] using e

def cost (s : ℝ) := a.A s^2 + a.B s^2

theorem quadratic (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |cost a t - 1 - (1-a.K 0)*t^2| ≤ 5*t^3 := by
  have hp := ht.1
  have m : t ≤ 1/10 := by linarith [ht.2]
  have u : |(a.A t-1)^2| ≤ 4*t^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (first_A a hh hi ht) 2).trans_eq (by ring)
  have v : |(a.B t-t)*(a.B t+t)| ≤ 6*t^4 := by
    have k : |a.B t+t| ≤ 3*t := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hp]
      linarith [first_B a hh hi ht])
    rw [abs_mul]
    exact (mul_le_mul (cubic_B a hh hi ht) k (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have w : |2*(a.A t-1+a.K 0*t^2/2)| ≤ 4*t^3 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [cubic_A a hh hi ht]
  have e : cost a t - 1 - (1-a.K 0)*t^2 =
      (a.A t-1)^2 + 2*(a.A t-1+a.K 0*t^2/2) + (a.B t-t)*(a.B t+t) := by
    unfold cost
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add u w)) v).trans ?_)
  linarith [mul_le_mul_of_nonneg_right m (pow_nonneg hp 3)]

end
end Theory.JacobiBounds
