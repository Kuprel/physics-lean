import math.DiskConnection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global coordinates for the unit disk

The LLM base point has height sinh ρ sin θ and complex planar coordinate
cosh ρ cos θ exp(iφ). These formulas and their derivatives apply to all
paths. We use φ = ψ + t for global sphere angle ψ.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real
open scoped ComplexConjugate

def polarPoint (r φ : ℝ) := (r:ℂ) * Complex.exp (φ * Complex.I)
def polarSpeed (r φ dr dφ : ℝ) :=
  Complex.exp (φ * Complex.I) * ((dr:ℂ) + (r*dφ:ℝ) * Complex.I)

theorem polar_deriv {r φ : ℝ → ℝ} {t dr dφ : ℝ} (hr : HasDerivAt r dr t)
    (hφ : HasDerivAt φ dφ t) :
    HasDerivAt (fun s => polarPoint (r s) (φ s)) (polarSpeed (r t) (φ t) dr dφ) t := by
  apply (hr.ofReal_comp.mul (hφ.ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  simp only [polarSpeed, Complex.ofReal_mul]
  ring

theorem polar_sq (r φ : ℝ) : ‖polarPoint r φ‖^2 = r^2 := by
  simp [polarPoint]

theorem polar_speed (r φ dr dφ : ℝ) : ‖polarSpeed r φ dr dφ‖^2 = dr^2 + (r*dφ)^2 := by
  rw [polarSpeed, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem polar_pair (r φ dr dφ : ℝ) :
    (conj (polarPoint r φ) * polarSpeed r φ dr dφ).im = r^2*dφ := by
  have h : conj (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  rw [polarPoint, polarSpeed, map_mul, Complex.conj_ofReal, mul_assoc, ← mul_assoc
    (conj (Complex.exp _)), h]
  simp
  ring

def radius (ρ θ : ℝ) := cosh ρ * cos θ
def altitude (ρ θ : ℝ) := sinh ρ * sin θ
def dr (ρ θ u v : ℝ) := sinh ρ * u * cos θ + cosh ρ * (-sin θ * v)
def dh (ρ θ u v : ℝ) := cosh ρ * u * sin θ + sinh ρ * (cos θ * v)

theorem base_deriv {ρ θ φ : ℝ → ℝ} {s u v w : ℝ} (hρ : HasDerivAt ρ u s)
    (hθ : HasDerivAt θ v s) (hφ : HasDerivAt φ w s) :
    HasDerivAt (fun a => (polarPoint (radius (ρ a) (θ a)) (φ a), altitude (ρ a) (θ a)))
      (polarSpeed (radius (ρ s) (θ s)) (φ s) (dr (ρ s) (θ s) u v) w,
        dh (ρ s) (θ s) u v) s :=
  (polar_deriv (hρ.cosh.mul hθ.cos) hφ).prodMk (hρ.sinh.mul hθ.sin)

theorem base_square (ρ θ u v : ℝ) :
    dr ρ θ u v ^ 2 + dh ρ θ u v ^ 2 = (sin θ ^ 2 + sinh ρ ^ 2) * (u^2 + v^2) := by
  unfold dr dh
  linear_combination (u^2 * sin θ ^ 2 + v^2 * sin θ ^ 2) * cosh_sq_sub_sinh_sq ρ +
    (u^2 * sinh ρ ^ 2 + v^2 * sinh ρ ^ 2) * sin_sq_add_cos_sq θ

theorem global_chart {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < sin θ) (φ : ℝ) :
    Chart (polarPoint (radius ρ θ) φ) (altitude ρ θ) (sin θ ^ 2) (sinh ρ ^ 2) := by
  refine ⟨sq_pos_of_pos hθ, sq_pos_of_pos (sinh_pos_iff.mpr hρ), ?_, ?_⟩
  · rw [polar_sq, radius, mul_pow, Real.cosh_sq', Real.cos_sq', mul_comm]
  · rw [altitude, mul_pow, mul_comm]

end
end Theory.Droplet
