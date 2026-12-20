import math.Schwarzschild

/-!
# A spherical Einstein-frame metric with a running circle radius

The four coordinates are advanced time, radius, polar angle and azimuth.
The line element is r times (−f dv² + 2 dv dr + C dΩ²). It extends across
any zeros of f. We compute its connection for arbitrary radial f using
2 b = 1/r and 2 a = f' + f/r. The chart below is realized on smooth
functions in ConicalSolution.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A]
abbrev Tensor (A : Type*) := Matrix (Fin 4) (Fin 4) A

def metric (r f C s : A) : Tensor A :=
  !![-r*f,r,0,0; r,0,0,0; 0,0,r*C,0; 0,0,0,r*C*s^2]

def inverse (u f D t : A) : Tensor A :=
  !![0,u,0,0; u,u*f,0,0; 0,0,u*D,0; 0,0,0,u*D*t^2]

def gamma (f a b C s c t : A) : Fin 4 → Tensor A :=
  ![!![a,0,0,0; f*a,-a,0,0; 0,0,0,0; 0,0,0,0],
    !![0,0,0,0; -a,2*b,0,0; 0,0,b,0; 0,0,0,b],
    !![0,0,-C*b,0; 0,0,-C*b*f,0; 0,b,0,0; 0,0,0,c*t],
    !![0,0,0,-C*b*s^2; 0,0,0,-C*b*f*s^2; 0,0,0,-s*c; 0,b,c*t,0]]

theorem symmetric (r f C s : A) : (metric r f C s)ᵀ = metric r f C s := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invertible {r u C D s t : A} (f : A) (hu : r*u = 1) (hD : C*D = 1)
    (ht : s*t = 1) : metric r f C s * inverse u f D t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric,inverse,Matrix.mul_apply,Fin.sum_univ_four] <;> grind

theorem torsion (f a b C s c t : A) : TorsionFree (gamma f a b C s c t) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

variable [Algebra ℝ A]

structure Chart (δ : Fin 4 → Derivation ℝ A A) (r f a b C s c t Z : A) : Prop where
  radial : r*(2*b) = 1
  angular : s*t = 1
  dr : ∀ i, δ i r = if i = 1 then 1 else 0
  df : ∀ i, δ i f = if i = 1 then 2*(a-b*f) else 0
  da : ∀ i, δ i a = if i = 1 then Z-2*b*a else 0
  db : ∀ i, δ i b = if i = 1 then -(2*b^2) else 0
  scale : ∀ i, δ i C = 0
  ds : ∀ i, δ i s = if i = 2 then c else 0
  dc : ∀ i, δ i c = if i = 2 then -s else 0
  dt : ∀ i, δ i t = if i = 2 then -(c*t^2) else 0

namespace Chart
variable {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z : A}

theorem compatible (h : Chart δ r f a b C s c t Z) :
    Compatible δ (gamma f a b C s c t) (metric r f C s) := by
  have hr := h.radial
  have hs := h.angular
  intro k
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gamma,metric,Matrix.mul_apply,Fin.sum_univ_four,Derivation.leibniz,
      Derivation.leibniz_pow,h.dr,h.df,h.scale,h.ds] <;> grind

theorem connection (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) :
    leviCivita δ (metric r f C s) (inverse (2*b) f D t) = gamma f a b C s c t := by
  funext k
  exact (leviCivita_unique δ _ _ _ (symmetric _ _ _ _) (invertible f h.radial hd h.angular)
    (torsion _ _ _ _ _ _ _) h.compatible k).symm

end Chart
end Theory.ThermalSphere
