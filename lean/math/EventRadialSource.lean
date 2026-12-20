import math.EventRadialPlanes

/-!
# The mixed Einstein tensor without the reciprocal condition

The time and radial entries can now differ. Derive them from the
Levi-Civita connection instead of imposing an equation of state.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Matrix Curvature

variable {A : Type*} [CommRing A]

def ricciList (u f d k l e : A) : Fin 4 → A :=
  let t := -(d*l+e*k)
  let a := -(d*k*u)
  let b := -((d*k+e*f)*u)
  let y := (1-d*f)*u^2
  ![t+2*a,t+2*b,a+b+y,a+b+y]

def half (u f d k l e : A) : A := -(d*l+e*k) - 2*d*k*u - 2*(d*k+e*f)*u + (1-d*f)*u^2

def source (u f d k l e : A) : Fin 4 → A :=
  let t := d*l+e*k
  let a := d*k*u
  let b := (d*k+e*f)*u
  let y := (1-d*f)*u^2
  ![2*b-y,2*a-y,t+a+b,t+a+b]

namespace Jet
variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}
  {r u f fi d di s co cs k l e : A} (h : Jet δ r u f fi d di s co cs k l e)
  (z : ∀ i : Fin 4, i ≠ 1 → δ i e = 0)
include h z

theorem ricci_entry (i j : Fin 4) :
    ricci δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs)) i j =
      ricciList u f d k l e j * metric r f (fi*di) s j i := by
  rw [Schwarzschild.ricci_of_sectional δ _ _ _ (fun a b m n => h.components z m n a b)]
  congr 1
  fin_cases j <;> simp [planes,Fin.sum_univ_four,ricciList] <;> ring

theorem half_scalar :
    (1/2 : ℝ) • Curvature.scalar δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs))
      (inverse u (f*d) fi cs) = half u f d k l e := by
  have a := h.radius_unit
  have b := h.sine_unit
  have c := h.unit
  have w := h.inverse_radial
  have eq : Curvature.scalar δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs))
      (inverse u (f*d) fi cs) = 2*half u f d k l e := by
    rw [Curvature.scalar]
    simp only [h.ricci_entry z]
    simp [inverse,metric,Fin.sum_univ_four,half,ricciList]
    grind
  have id : algebraMap ℝ A (1/2) * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℝ A) (show (1/2:ℝ)*2 = 1 by norm_num)
  rw [eq,Algebra.smul_def,← mul_assoc,id,one_mul]

theorem tensor (i j : Fin 4) :
    einstein δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs))
      (metric r f (fi*di) s) (inverse u (f*d) fi cs) i j =
    source u f d k l e j * metric r f (fi*di) s i j := by
  rw [einstein,h.half_scalar z,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h.ricci_entry z]
  fin_cases i <;> fin_cases j <;> simp [source,metric,ricciList,half] <;> ring

theorem mixed :
    inverse u (f*d) fi cs *
      einstein δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs))
        (metric r f (fi*di) s) (inverse u (f*d) fi cs) =
      diagonal (source u f d k l e) := by
  have eq : einstein δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs))
      (metric r f (fi*di) s) (inverse u (f*d) fi cs) =
      metric r f (fi*di) s * diagonal (source u f d k l e) := by
    ext i j
    rw [h.tensor z,mul_diagonal,mul_comm]
  rw [eq,← Matrix.mul_assoc,mul_eq_one_comm.mp
    (pair h.radius_unit h.unit h.inverse_radial h.sine_unit),one_mul]

end Jet
end
end Theory.EventGeometry.Spherical.Radial
