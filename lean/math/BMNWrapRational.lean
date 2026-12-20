import math.BMNWrapSum

/-!
# A single rational expression for truncation estimates
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

def numerator (q : ℝ) :=
  1240029*q^18 - 3326427*q^16 + 2880279*q^14 - 763992*q^12 - 10935*q^10 +
  51516*q^8 - 19818*q^6 + 5373*q^4 - 828*q^2 + 80

def denominator (q : ℝ) := depth q*depth (q-1)*depth (q+1)*joint q^4

theorem den_pos (q : ℝ) : 0 < denominator q := by
  unfold denominator
  exact mul_pos (mul_pos (mul_pos (depth_pos _) (depth_pos _)) (depth_pos _))
    (pow_pos (joint_pos _) _)

def magnitude (q : ℝ) := 288*numerator q/(q^5*denominator q)

theorem mass_rational {q : ℝ} (h : 0 < q) :
    -(middleMass q + sideMass q - sideMass (-q)) = magnitude q := by
  have a := link_pos q
  have b := link_pos (-q)
  have c := depth_pos q
  have d := depth_pos (q-1)
  have e := depth_pos (q+1)
  unfold magnitude denominator middleMass sideMass tip stair
  rw [joint_eq,show depth (-q) = depth q by simp [depth],
    show depth (-q+1) = depth (q-1) by unfold depth; ring]
  field_simp
  unfold depth link numerator
  ring

theorem charge_magnitude (m : ℕ) : -contribution m = magnitude ((m:ℝ)+1) := by
  rw [contribution,(single_charge (by simp : 1 ≤ (m:ℝ)+1)).value,mass_rational (by positivity)]

/-- Successive approximations written using n(n+1) to preserve the
reflection n ↦ -n-1. -/
def shortBound (n : ℝ) :=
  let w := n*(n+1)
  (252*w^3-5392/5*w^2+10672/3*w-12864176/945)/w^7

def longBound (n : ℝ) := shortBound n + 27820712/(405*(n*(n+1))^8)

end
end Theory.PlaneWave.Wrapping
