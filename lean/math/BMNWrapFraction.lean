import math.BMNWrapFactors

/-!
# A polynomial certificate for the partial fraction decomposition
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

def mainNum (q y : ℝ) :=
  top₁ q*y^3+top₂ q*joint q*y^2+top₃ q*joint q^2*y+top₄ q*joint q^3

def crossNum (q y : ℝ) := sideNum q y*link (-q)^4*shiftedBox (-q) y

def productBox (q y : ℝ) :=
  81*y^4+216*y^3-432*(q^2-1)*y^2-384*(6*q^2-1)*y+256*joint q

theorem product_box (q y : ℝ) :
    shiftedBox (-q) y*shiftedBox q y = productBox q y := by
  unfold shiftedBox link productBox joint
  ring

theorem certificate (q y : ℝ) :
    -147456*q^2*(3*y-4)^2*depth q*joint q^4 =
      mainNum q y*depth q*productBox q y + y^4*(crossNum q y+crossNum (-q) y) := by
  unfold mainNum crossNum sideNum shiftedBox link side₁ side₀
  unfold top₁ top₂ top₃ top₄ depth productBox joint
  ring

end
end Theory.PlaneWave.Wrapping
