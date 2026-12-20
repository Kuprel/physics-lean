import math.EventSectional

/-!
# Source coefficients of the static spherical metric

The Einstein tensor with its first index raised has two repeated
eigenvalues. Multiplying them by squared areal radius gives −D and T.
The radial pressure is the negative of the energy density.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Matrix Curvature

def densityTerm (x f a : ℝ) := 1-f-2*x*a
def pressureTerm (x a j : ℝ) := x*(3*a+2*x*j)

variable {A : Type*} [CommRing A]

def alongPlane (u k l : A) := -l-2*k*u
def alongSphere (u f k : A) := (1-f)*u^2-2*k*u
def source (u f k l : A) : Fin 4 → A :=
  ![-alongSphere u f k,-alongSphere u f k,-alongPlane u k l,-alongPlane u k l]

theorem source_at {r : ℝ} (p : 0 < r) (f a j : ℝ) :
    let x := r^2
    let D := densityTerm x f a
    let T := pressureTerm x a j
    x • source r⁻¹ f (r*a) (a+2*x*j) = ![-D,-D,T,T] := by
  dsimp only
  funext i
  fin_cases i <;> simp [source,densityTerm,pressureTerm,alongSphere,alongPlane,p.ne'] <;>
    field_simp <;> ring

namespace Chart

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A} {r u f fi s co cs k l : A}
  (h : Chart δ r u f fi s co cs k l)
include h

theorem ricci_entry (i j : Fin 4) :
    ricci δ (leviCivita δ (metric r f fi s) (inverse u f fi cs)) i j =
    ![alongPlane u k l,alongPlane u k l,alongSphere u f k,alongSphere u f k] j *
      metric r f fi s j i := by
  rw [Schwarzschild.ricci_of_sectional δ _ _ _ (fun a b m n => h.components m n a b)]
  congr 1
  fin_cases j <;> simp [sectional,Fin.sum_univ_four,alongPlane,alongSphere] <;> ring

theorem half_scalar :
    (1/2 : ℝ) • Curvature.scalar δ (leviCivita δ (metric r f fi s) (inverse u f fi cs))
      (inverse u f fi cs) = alongPlane u k l + alongSphere u f k := by
  have a := h.radius_unit
  have b := h.sine_unit
  have d := h.unit
  have eq : Curvature.scalar δ (leviCivita δ (metric r f fi s) (inverse u f fi cs))
      (inverse u f fi cs) = 2*(alongPlane u k l + alongSphere u f k) := by
    rw [Curvature.scalar]
    simp only [h.ricci_entry]
    simp [inverse,metric,Fin.sum_univ_four]
    grind
  have id : algebraMap ℝ A (1/2) * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℝ A) (show (1/2:ℝ)*2 = 1 by norm_num)
  rw [eq,Algebra.smul_def,← mul_assoc,id,one_mul]

theorem tensor (i j : Fin 4) :
    einstein δ (leviCivita δ (metric r f fi s) (inverse u f fi cs))
      (metric r f fi s) (inverse u f fi cs) i j =
    source u f k l j * metric r f fi s i j := by
  rw [einstein,h.half_scalar,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h.ricci_entry]
  fin_cases i <;> fin_cases j <;> simp [source,metric] <;> ring

theorem mixed :
    inverse u f fi cs * einstein δ (leviCivita δ (metric r f fi s) (inverse u f fi cs))
      (metric r f fi s) (inverse u f fi cs) = diagonal (source u f k l) := by
  have eq : einstein δ (leviCivita δ (metric r f fi s) (inverse u f fi cs))
      (metric r f fi s) (inverse u f fi cs) = metric r f fi s * diagonal (source u f k l) := by
    ext i j
    rw [h.tensor,mul_diagonal,mul_comm]
  rw [eq,← Matrix.mul_assoc,mul_eq_one_comm.mp
    (inverse_rule h.radius_unit h.unit h.sine_unit),one_mul]

end Chart
end
end Theory.EventGeometry.Spherical
