import math.LLMGlobal
import math.AdSGlobal

/-!
# Bounded coordinates on the disk vacuum geometry

Use x = sech² ρ in the AdS factor and y = cos² θ on the five-sphere.
The two three-sphere arguments denote squared speeds in their unit
metrics. The volume factor is relative to their two unit volumes.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set Real AdSNormal

def opticalX (ρ : ℝ) := (cosh ρ ^ 2)⁻¹

def opticalSpeed (ρ : ℝ) := -2 * sinh ρ / cosh ρ ^ 3

theorem x_mem {ρ : ℝ} (h : 0 < ρ) : opticalX ρ ∈ Ioo (0:ℝ) 1 := by
  have e := sinh_pos_iff.mpr h
  rw [opticalX,cosh_sq']
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by nlinarith)⟩

theorem optical_deriv (ρ : ℝ) : HasDerivAt opticalX (opticalSpeed ρ) ρ := by
  apply (((hasDerivAt_cosh ρ).pow 2).inv (pow_ne_zero _ (cosh_pos ρ).ne')).congr_deriv
  unfold opticalSpeed
  have := (cosh_pos ρ).ne'
  simp only [Pi.pow_apply]
  push_cast
  field_simp

def line (x y dt dx dy dφ u v : ℝ) :=
  -dt^2/x + dx^2/(4*x^2*(1-x)) + (1-x)/x*u +
    dy^2/(4*y*(1-y)) + y*dφ^2 + (1-y)*v

theorem x_factor {ρ : ℝ} (h : 0 < ρ) (dt a u : ℝ) :
    -dt^2/opticalX ρ + (opticalSpeed ρ * a)^2/(4*opticalX ρ^2*(1-opticalX ρ)) +
      (1-opticalX ρ)/opticalX ρ*u =
      -(cosh ρ)^2*dt^2 + a^2 + sinh ρ^2*u := by
  have c := (cosh_pos ρ).ne'
  have s := (sinh_pos_iff.mpr h).ne'
  have e : 1 - opticalX ρ = sinh ρ ^ 2 / cosh ρ ^ 2 := by
    rw [opticalX]
    field_simp
    linarith [cosh_sq' ρ]
  rw [e,opticalX,opticalSpeed]
  field_simp
  ring

theorem y_factor {θ : ℝ} (h : θ ∈ Ioo 0 (π/2)) (b : ℝ) :
    (speed θ * b)^2/(4*coord θ*(1-coord θ)) = b^2 := by
  obtain ⟨s,c⟩ := interior h
  rw [coord,← sin_sq,speed]
  field_simp
  ring

theorem pullback {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo 0 (π/2))
    (dt a b dφ u v : ℝ) :
    line (opticalX ρ) (coord θ) dt (opticalSpeed ρ*a) (speed θ*b) dφ u v =
      Droplet.global ρ θ dt a b dφ u v := by
  rw [line,x_factor hρ,y_factor hθ,coord,← sin_sq,Droplet.global]

/-- Positive square root of the absolute determinant on the chart. -/
def density (x y : ℝ) := (1-x)*(1-y)/(4*x^3)

theorem det (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < density x y ∧
    (-1/x)*(4*x^2*(1-x))⁻¹*((1-x)/x)^3*(4*y*(1-y))⁻¹*y*(1-y)^3 = -(density x y)^2 := by
  have h := sub_pos.mpr hx.2
  have g := sub_pos.mpr hy.2
  have a := hx.1
  have b := hy.1
  unfold density
  constructor
  · positivity
  field_simp

end
end Theory.KaluzaKlein
