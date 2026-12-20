import math.BMNWrapShifted

/-!
# Real factors of the leading virtual-particle integrand
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real

/-- Virtual momentum x and positive integer charge q, as a real variable.
The coefficient of t⁴ from equation (67) in arXiv:0807.0399. The measure
dx/(2π) is supplied by Mass. At the two removable singularities for q=1
the value of the quotient is immaterial for the integral. -/
def mirror (q x : ℝ) :=
  -147456*q^2*(3*(x^2+q^2)-4)^2 / ((x^2+q^2)^4*box (q-1) x*box (q+1) x)

def link (q : ℝ) := 3*q^2+3*q+1
def joint (q : ℝ) := 9*q^4-3*q^2+1
def shiftedBox (q y : ℝ) := 9*y^2+12*(1+3*q)*y+16*link q

theorem link_pos (q : ℝ) : 0 < link q := by
  rw [link,show 3*q^2+3*q+1 = 3*(q+1/2)^2+1/4 by ring]
  positivity

theorem joint_eq (q : ℝ) : joint q = link q*link (-q) := by unfold joint link; ring
theorem joint_pos (q : ℝ) : 0 < joint q := (joint_eq q).symm ▸ mul_pos (link_pos q) (link_pos (-q))

theorem box_right (q x : ℝ) : box (q+1) x = shiftedBox q (x^2+q^2) := by
  unfold box depth shiftedBox link
  ring

theorem box_left (q x : ℝ) : box (q-1) x = shiftedBox (-q) (x^2+q^2) := by
  unfold box depth shiftedBox link
  ring

theorem box_neg (r x : ℝ) : box (-r) x = box r x := by simp [box,depth]

def top₁ (q : ℝ) := -7776*q^2*(243*q^10-1053*q^8+1269*q^6-531*q^4+69*q^2-1)
def top₂ (q : ℝ) := -15552*q^2*(27*q^8-81*q^6+81*q^4-26*q^2+2)
def top₃ (q : ℝ) := 13824*q^2*(3*q^2-2)*(3*q^2-1)
def top₄ (q : ℝ) := -9216*q^2

def side₁ (q : ℝ) := 3*(18*q^5+36*q^4+6*q^3-18*q^2-9*q-1)
def side₀ (q : ℝ) := 4*q*(3*q+1)*(9*q^4+9*q^3-18*q^2-24*q-7)
def sideNum (q y : ℝ) := -5832*q*(q+1)*(side₁ q*y+side₀ q)

def middle (q x : ℝ) :=
  top₁ q/joint q^4*pole q 1 x + top₂ q/joint q^3*pole q 2 x +
  top₃ q/joint q^2*pole q 3 x + top₄ q/joint q*pole q 4 x

def side (q x : ℝ) := sideNum q (x^2+q^2)/(depth q*link q^4*box (q+1) x)

/-- Discrete primitives for the rational part of the answer. -/
def tip (q : ℝ) := 1296*q/depth q
def stair (q : ℝ) :=
  -1296/link q + 3240/link q^2 - 1944/link q^3 + 324/link q^4

def sideMass (q : ℝ) := tip (q+1)-tip q-stair q
def middleMass (q : ℝ) := stair (-q)-stair q+864/q^3-1440/q^5

end
end Theory.PlaneWave.Wrapping
