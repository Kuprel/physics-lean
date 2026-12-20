import math.ConicalGeometry
import math.Maxwell

/-!
# Electric and magnetic sources on the spherical chart

The electric strength occupies the advanced-time and radius block.
The magnetic strength occupies the two-sphere. The two fields are
independent. We compute their stress with the library Maxwell tensor.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A]

def field (X Y : A) : Tensor A :=
  !![0,X,0,0; -X,0,0,0; 0,0,0,Y; 0,0,-Y,0]

def shape (f C s : A) : Tensor A :=
  !![f,-1,0,0; -1,0,0,0; 0,0,C,0; 0,0,0,C*s^2]

theorem skew (X Y : A) : (field X Y)ᵀ = -field X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [field]

theorem raised (u f D t X Y : A) :
    inverse u f D t * field X Y * inverse u f D t =
      field (-(u^2*X)) (u^2*D^2*t^2*Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,inverse,field] <;> ring

theorem invariant (u f D t X Y : A) :
    Maxwell.invariant (inverse u f D t) (field X Y) =
      2*u^2*((D*t*Y)^2-X^2) := by
  have hi : (inverse u f D t)ᵀ = inverse u f D t := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Maxwell.invariant,hi,Matrix.mul_assoc (field X Y)ᵀ,Matrix.mul_assoc (field X Y)ᵀ,
    raised]
  simp [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_four,field]
  ring

variable [Algebra ℝ A]

theorem doubled (X : A) :
    2*((1/4 : ℝ) • (2*X)) = X := by
  have q : (4:A) * algebraMap ℝ A (1/4 : ℝ) = 1 := by
    rw [← map_ofNat (algebraMap ℝ A) 4,←map_mul]
    norm_num
  rw [Algebra.smul_def]
  linear_combination X * q

theorem stress {r u C D s t : A} (f X Y : A) (hu : r*u = 1) (hd : C*D = 1)
    (hs : s*t = 1) :
    (2 : A) • Maxwell.stress (metric r f C s) (inverse u f D t) (field X Y) =
      (u * (X^2+(D*t*Y)^2)) • shape f C s := by
  ext i j
  rw [Maxwell.stress,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,mul_sub,
    Matrix.smul_apply,smul_eq_mul,← mul_assoc, invariant,
    mul_assoc (2 : A) (u^2),doubled]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,inverse,field,shape,metric] <;> grind

end Theory.ThermalSphere
