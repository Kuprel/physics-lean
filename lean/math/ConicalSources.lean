import math.ConicalFields
import math.ConicalRicci

/-!
# Trace-reversed Einstein equation with a scalar and two Maxwell fields

The field equations correspond to the kinetic terms
−3/2 (∂ log Φ)² − Φ³ F²/4 − Φ H²/4, with Φ positive.
We clear the factors of four to work in a commutative real algebra.
No horizon locations or thermodynamic quantities enter the equations.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A]

noncomputable def rhs (g gi : Tensor A) (r : A) (d : Fin 4 → A) (F H : Tensor A) :=
  (6:A) • vecMulVec d d +
    (r^3 • ((2:A) • Maxwell.stress g gi F) + r • ((2:A) • Maxwell.stress g gi H))

variable {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z : A}

theorem Chart.source (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) (X P : A) :
    rhs (metric r f C s) (inverse (2*b) f D t) r ![0,2*b,0,0]
      (field X 0) (field 0 (P*s)) =
      (6:A) • vecMulVec ![0,2*b,0,0] ![0,2*b,0,0] +
        (r^2 * X^2 + (D*P)^2) • shape f C s := by
  rw [rhs,stress f X 0 h.radial hd h.angular,stress f 0 (P*s) h.radial hd h.angular,
    smul_smul,smul_smul,← add_smul]
  have hu := h.radial
  have hs := h.angular
  congr 2
  grind

theorem Chart.gravity_iff (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) (X P : A) :
    (4:A) • ricci δ (leviCivita δ (metric r f C s) (inverse (2*b) f D t)) =
      rhs (metric r f C s) (inverse (2*b) f D t) r ![0,2*b,0,0]
        (field X 0) (field 0 (P*s)) ↔
    4*Z = r^2*X^2+(D*P)^2 ∧
      4*(1-2*C*b*(a-b*f)) = C*(r^2*X^2+(D*P)^2) := by
  rw [h.ricci_eq hd,h.source hd]
  constructor
  · intro e
    have e01 := congrFun (congrFun e 0) 1
    have e22 := congrFun (congrFun e 2) 2
    simp [curvatureSource,vecMulVec,shape] at e01 e22
    exact ⟨by linear_combination -e01,by linear_combination e22⟩
  rintro ⟨e,z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvatureSource,vecMulVec,shape] <;> grind

end Theory.ThermalSphere
