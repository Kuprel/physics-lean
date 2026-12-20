import math.ConicalGeometry

/-!
# Ricci curvature of the four-dimensional metric

The variable Z is the combination (f'' + 2 f'/r)/2. We keep the
radial derivatives symbolic until the curvature has been computed.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A]

def curvatureSource (f b s Z W : A) : Tensor A :=
  !![f*Z,-Z,0,0; -Z,6*b^2,0,0; 0,0,W,0; 0,0,0,W*s^2]

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z : A}

theorem Chart.curved (h : Chart δ r f a b C s c t Z) :
    ricci δ (gamma f a b C s c t) =
      curvatureSource f b s Z (1-2*C*b*(a-b*f)) := by
  have hs := h.angular
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci,Schwarzschild.curvature_apply,Fin.sum_univ_four,gamma,curvatureSource,
      Derivation.leibniz,Derivation.leibniz_pow,Schwarzschild.deriv_two,h.scale,h.ds,
      h.dc,h.dt,h.df,h.da,h.db] <;> grind

theorem Chart.ricci_eq (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) :
    ricci δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t)) =
      curvatureSource f b s Z (1-2*C*b*(a-b*f)) := by
  rw [h.connection hd,h.curved]

end Theory.ThermalSphere
