import math.EventSphericalJet

/-!
# Independent time and radial coefficients

Use the time and radial block diag(-f,1/(d*f)). The positive
function d is independent of f. At an ordinary radius k and l
are half the first and second derivatives of f, and e is half
the first derivative of d. The reciprocal case is d = 1.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Matrix Curvature

variable {A : Type*} [CommRing A]

def gamma (r u f fi d di s co cs k e : A) : Fin 4 → Matrix (Fin 4) (Fin 4) A :=
  ![!![0,k*fi,0,0; k*f*d,0,0,0; 0,0,0,0; 0,0,0,0],
    !![k*fi,0,0,0; 0,-(k*fi+e*di),0,0; 0,0,u,0; 0,0,0,u],
    !![0,0,0,0; 0,0,-(r*f*d),0; 0,u,0,0; 0,0,0,co*cs],
    !![0,0,0,0; 0,0,0,-(r*f*d*s^2); 0,0,0,-(s*co); 0,u,co*cs,0]]

def planes (u f d k l e : A) : Matrix (Fin 4) (Fin 4) A :=
  !![0,-(d*l+e*k),-(d*k*u),-(d*k*u);
    -(d*l+e*k),0,-((d*k+e*f)*u),-((d*k+e*f)*u);
    -(d*k*u),-((d*k+e*f)*u),0,(1-d*f)*u^2;
    -(d*k*u),-((d*k+e*f)*u),(1-d*f)*u^2,0]

variable {r u f fi d di s co cs k l e : A}

theorem symmetric (i j : Fin 4) : planes u f d k l e i j = planes u f d k l e j i := by
  fin_cases i <;> fin_cases j <;> simp [planes]

theorem pair (hu : r*u = 1) (hf : f*fi = 1) (hd : d*di = 1) (hs : s*cs = 1) :
    metric r f (fi*di) s * inverse u (f*d) fi cs = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric,inverse,Matrix.mul_apply,Fin.sum_univ_four] <;> grind

theorem torsion : TorsionFree (gamma r u f fi d di s co cs k e) := by
  intro i j m
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [gamma]

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}

structure Jet (δ : Fin 4 → Derivation ℝ A A) (r u f fi d di s co cs k l e : A) : Prop
    extends base : Chart δ r u f fi s co cs k l where
  inverse_radial : d*di = 1
  radial : ∀ i, δ i d = if i = 1 then 2*e else 0

namespace Jet
variable (h : Jet δ r u f fi d di s co cs k l e)
include h

theorem di_deriv (i : Fin 4) :
    δ i di = if i = 1 then -(2*e*di^2) else 0 := by
  rw [Schwarzschild.deriv_inv _ h.inverse_radial,h.radial]
  split_ifs <;> ring

theorem compatible :
    Compatible δ (gamma r u f fi d di s co cs k e) (metric r f (fi*di) s) := by
  have a := h.radius_unit
  have b := h.sine_unit
  have w := h.unit
  have z := h.inverse_radial
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [gamma,metric,Matrix.mul_apply,Fin.sum_univ_four,Derivation.leibniz,
      Derivation.leibniz_pow,h.radius,h.sine,h.first,h.base.inv_deriv,h.di_deriv] <;> grind

theorem levi :
    leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs) =
      gamma r u f fi d di s co cs k e := by
  have a : (metric r f (fi*di) s)ᵀ = metric r f (fi*di) s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [metric]
  funext i
  exact (leviCivita_unique δ _ _ _ a
    (pair h.radius_unit h.unit h.inverse_radial h.sine_unit) torsion h.compatible i).symm

end Jet
end
end Theory.EventGeometry.Spherical.Radial
