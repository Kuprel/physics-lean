import math.LatitudeModes
import math.SeparatedOperator
import math.ProductChart

/-!
# Wave operators of the unit product metric

Use the negative Laplacian on a sphere and the Lorentzian box on AdS.
The nonconstant radial and latitude coefficients come from divergence
against the chart volume. Time and cyclic angles are Killing coordinates.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal Set

def sphere (h : ℝ) : Coefficients where
  second y := -4*y*(1-y)
  first y := -4*(1-(1+h)*y)
  cyclic y := -1/y
  inner y := 1/(1-y)

def anti : Coefficients where
  second x := 4*x^2*(1-x)
  first x := -4*x*(1+x)
  cyclic x := -x
  inner x := -x/(1-x)

theorem angular_reduce (h m l : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    reduce (sphere h) (-m^2) (eigen (h-1) l) f y = latitude h m l f y := by
  unfold reduce latitude sphere
  ring

theorem radial_reduce (l μ ω : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    reduce anti (-ω^2) (eigen 1 l) f x =
      x * (ω^2 * f x - radial 4 l μ f x) + μ * f x := by
  have a := hx.1.ne'
  have b := (sub_pos.mpr hx.2).ne'
  unfold reduce anti radial eigen
  field_simp
  ring

theorem radial_part (l Δ μ : ℝ) (hm : Δ*(Δ-4) = μ) (hd : 0 < left 4 Δ)
    (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    reduce anti (-(2*r+l+Δ)^2) (eigen 1 l) (mode 4 l Δ r) x =
      μ * mode 4 l Δ r x := by
  rw [radial_reduce l μ _ _ hx,mode_eigen 4 l Δ μ hm hd r hx,sub_self,mul_zero,zero_add]

/-- Inverse metric entries multiplied by the chart density. -/
theorem flux_factors (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    density x y * anti.second x = (1-y) * ((1-x)^2/x) ∧
    density x y * (sphere 2).second y = -(1-x)/x^3 * (y*(1-y)^2) := by
  have a := hx.1.ne'
  simp only [density,anti,sphere]
  constructor <;> field_simp

theorem radial_drift (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (fun t => density t y * anti.second t) x = density x y * anti.first x := by
  have h : (fun t => density t y * anti.second t) =ᶠ[nhds x]
      (fun t => (1-y) * ((1-t)^2/t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have := ht.1.ne'
    simp only [density,anti]
    field_simp
  have e := (((hasDerivAt_id' x).const_sub 1).fun_pow 2).fun_div (hasDerivAt_id' x) hx.1.ne'
  rw [h.deriv_eq,(e.const_mul (1-y)).deriv]
  simp only [density,anti]
  have := hx.1.ne'
  push_cast
  field_simp
  ring

theorem sphere_drift (x y : ℝ) :
    deriv (fun t => density x t * (sphere 2).second t) y =
      density x y * (sphere 2).first y := by
  have h : (fun t => density x t * (sphere 2).second t) =
      (fun t => -(1-x)/x^3 * (t*(1-t)^2)) := by
    funext t
    simp only [density,sphere]
    ring
  have e := (hasDerivAt_id' y).fun_mul (((hasDerivAt_id' y).const_sub 1).fun_pow 2)
  rw [h,(e.const_mul (-(1-x)/x^3)).deriv]
  simp only [density,sphere]
  push_cast
  ring

end
end Theory.KaluzaKlein
