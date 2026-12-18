import math.AdSScalar

/-!
# The global AdS radial operator

In x = cos² ρ the conformal boundary is at zero and the center is at one.
Conjugate the radial Klein–Gordon operator by
x^(Δ/2) (1-x)^(ℓ/2). The two apparent poles cancel by the indicial
equations at the two ends. The residual operator is of Jacobi type.
-/
namespace Theory.AdSNormal
open Set Filter
open scoped Topology ContDiff
noncomputable section

def left (d Δ : ℝ) := Δ - d/2 + 1
def right (d l : ℝ) := l + d/2

def powers (b a x : ℝ) := x^b * (1-x)^a
def envelope (l Δ : ℝ) := powers (Δ/2) (l/2)
def slope (b a x : ℝ) := b/x - a/(1-x)
def curvature (b a x : ℝ) := -b/x^2 - a/(1-x)^2

def radial (d l μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -4*x*(1-x) * deriv (deriv f) x - 4*(1-d/2-x) * deriv f x +
    (l*(l+d-2)/(1-x) + μ/x) * f x

def jacobi (b a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -4*x*(1-x) * deriv (deriv f) x - 4*(b-(a+b)*x) * deriv f x +
    (a+b-1)^2 * f x

variable {x : ℝ}

theorem powers_pos (b a : ℝ) (h : x ∈ Ioo (0:ℝ) 1) : 0 < powers b a x :=
  mul_pos (Real.rpow_pos_of_pos h.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr h.2) _)

theorem powers_deriv (b a : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (powers b a) (powers b a x * slope b a x) x := by
  have hx := h.1
  have hy := sub_pos.mpr h.2
  have hu := Real.hasDerivAt_rpow_const (x := x) (p := b) (.inl hx.ne')
  have hv := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := a) (.inl hy.ne')
  apply (hu.fun_mul hv).congr_deriv
  rw [Real.rpow_sub hx, Real.rpow_sub hy, Real.rpow_one, Real.rpow_one]
  unfold powers slope
  ring

theorem slope_deriv (b a : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slope b a) (curvature b a x) x := by
  have h₁ := (hasDerivAt_const x b).div (hasDerivAt_id' x) h.1.ne'
  have h₂ := (hasDerivAt_const x a).div ((hasDerivAt_id' x).const_sub 1) (sub_pos.mpr h.2).ne'
  apply (h₁.sub h₂).congr_deriv
  simp [curvature]

theorem first (b a : ℝ) {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u x) (h : x ∈ Ioo (0:ℝ) 1) :
    deriv (fun y => powers b a y * u y) x =
      powers b a x * (deriv u x + slope b a x * u x) := by
  rw [((powers_deriv b a h).fun_mul hu.hasDerivAt).deriv]
  ring

theorem second (b a : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (h : x ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (fun y => powers b a y * u y)) x =
      powers b a x * (deriv (deriv u) x + 2*slope b a x * deriv u x +
        (slope b a x ^ 2 + curvature b a x) * u x) := by
  have hd := hu.differentiable (by norm_num)
  have h₂ := (hu.deriv' (n := 1)).differentiable one_ne_zero
  have he : deriv (fun y => powers b a y * u y) =ᶠ[𝓝 x]
      (fun y => powers b a y * (deriv u y + slope b a y * u y)) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h)).mono fun y hy => first b a (hd y) hy
  rw [he.deriv_eq, ((powers_deriv b a h).fun_mul
    ((h₂ x).hasDerivAt.fun_add ((slope_deriv b a h).fun_mul (hd x).hasDerivAt))).deriv]
  ring

set_option maxHeartbeats 600000 in
theorem conjugate (d l Δ μ : ℝ) (hm : Δ*(Δ-d) = μ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (h : x ∈ Ioo (0:ℝ) 1) :
    radial d l μ (fun y => envelope l Δ y * u y) x =
      envelope l Δ x * jacobi (left d Δ) (right d l) u x := by
  have hx := h.1.ne'
  have hy := (sub_pos.mpr h.2).ne'
  unfold radial envelope jacobi left right
  rw [second _ _ hu h, first _ _ (hu.differentiable (by norm_num) x) h, ← hm]
  unfold slope curvature
  field_simp
  ring

end
end Theory.AdSNormal
