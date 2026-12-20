import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The sphere metric from the embedding in six dimensions
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace

abbrev Transverse := EuclideanSpace ℝ (Fin 4)

/-- The first two Euclidean coordinates are the polar plane with radius
radius(u) and angle φ. The remaining four are position(y). -/
def scale (u : ℝ) := 1+u/4
def radius (u : ℝ) := (1-u/4)/scale u
def azimuth (u : ℝ) := radius u ^ 2
def spatial (u : ℝ) := 1/scale u ^ 2
def position (y : Transverse) := (scale (‖y‖^2))⁻¹ • y

theorem scale_pos (y : Transverse) : 0 < scale (‖y‖^2) := by
  unfold scale
  positivity

theorem unit_sphere (y : Transverse) : azimuth (‖y‖^2) + ‖position y‖^2 = 1 := by
  have h := scale_pos y
  rw [azimuth,radius,position,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold scale at *
  field_simp
  ring

def vertical (y v : Transverse) := -⟪y,v⟫ / scale (‖y‖^2)^2

def horizontal (y v : Transverse) :=
  (vertical y v / 2) • y + (scale (‖y‖^2))⁻¹ • v

variable {f : ℝ → Transverse} {v : Transverse} {t : ℝ}

theorem radius_deriv (h : HasDerivAt f v t) :
    HasDerivAt (fun s => radius (‖f s‖^2)) (vertical (f t) v) t := by
  have d := h.norm_sq.div_const 4
  have p := scale_pos (f t)
  apply ((d.const_sub 1).div (d.const_add 1) p.ne').congr_deriv
  unfold vertical scale
  ring

theorem position_deriv (h : HasDerivAt f v t) :
    HasDerivAt (fun s => position (f s)) (horizontal (f t) v) t := by
  have d := (h.norm_sq.div_const 4).const_add 1
  have p := scale_pos (f t)
  have e : HasDerivAt (fun s => (scale (‖f s‖^2))⁻¹) (vertical (f t) v/2) t := by
    apply (d.inv p.ne').congr_deriv
    unfold vertical scale
    ring
  exact (e.smul h).congr_deriv (add_comm _ _)

theorem metric (y v : Transverse) (ω : ℝ) :
    vertical y v ^ 2 + (radius (‖y‖^2)*ω)^2 + ‖horizontal y v‖^2 =
      azimuth (‖y‖^2)*ω^2 + spatial (‖y‖^2)*‖v‖^2 := by
  have h := scale_pos y
  unfold horizontal
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
  unfold vertical azimuth spatial
  unfold scale at *
  field_simp
  ring

end
end Theory.PlaneWave.Sphere
