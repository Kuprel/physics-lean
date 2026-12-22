import math.ExpandingRows

/-!
# Two integrations for proper time differences

All coefficients are determined along the two compared histories.
Bounds hold on the whole time interval. Neither history has to be
close to the other for the identities or the constants to apply.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real OrderedVolume

variable {P Q : Parameters} (A : History P) (B : History Q) {t : ℝ}

def margin : ℝ :=
  ((1/2)*(1/32/2))^3 * (((1/24)*(1/64/2))^3 * ((1/128)^3/32))

theorem margin_pos : 0 < margin := by unfold margin; positivity

theorem volume : Lower (secondRow A B) (1/4) (1/32) margin := by
  have z : Lower (tests A) (1/4) 0 0 := by
    simpa using (tests_lower A (d := 0) le_rfl)
  have w (x : ℝ) (hx : x ∈ spanTime) : 1/24 ≤ firstWeight A B x := (first_range A B hx).1
  have k := (first_primitive A B).nonnegative (fun x hx => (by linarith [w x hx])) z
  have m : Lower (tests A) (1/4) (1/64/2) ((1/128)^3/32) := by
    rw [show (1:ℝ)/64/2 = 1/128 by norm_num]
    exact tests_lower A (by norm_num)
  have e := (first_primitive A B).lift (by norm_num) w z
    (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num) m
  unfold margin
  apply (second_primitive A B).lift (by norm_num) (fun x hx => (weight_range A B hx).1)
    k (by norm_num) (by norm_num)
  rw [show (1:ℝ)/32/2 = 1/64 by norm_num]
  exact e

end
end Theory.ExpandingHistory
