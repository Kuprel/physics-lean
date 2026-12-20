import math.AdSJacobi

/-!
# Scalar harmonics on odd spheres

In y = cos² θ the metric is a circle of squared radius y and a
(2h−1)-sphere of squared radius 1-y over a latitude interval.
Separate a circle weight of absolute value m and an inner spherical
harmonic of degree l. The remaining equation has a Jacobi basis.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set AdSNormal

def eigen (h k : ℝ) := k * (k+2*h)

def latitude (h m l : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  -4*y*(1-y) * deriv (deriv f) y - 4*(1-(1+h)*y) * deriv f y +
    (m^2/y + eigen (h-1) l / (1-y)) * f y

def angular (h m l : ℝ) (j : ℕ) (y : ℝ) :=
  powers (m/2) (l/2) y * poly (m+1) (l+h) j y

variable {y : ℝ}

theorem potential (h m l : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    -4*y*(1-y) * (AdSNormal.slope (m/2) (l/2) y ^ 2 + curvature (m/2) (l/2) y) -
      4*(1-(1+h)*y)*AdSNormal.slope (m/2) (l/2) y + (m^2/y + eigen (h-1) l / (1-y)) =
    eigen h (m+l) := by
  have a := hy.1.ne'
  have b := (sub_pos.mpr hy.2).ne'
  unfold AdSNormal.slope curvature eigen
  field_simp
  ring

theorem drift (h m l : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    -8*y*(1-y)*AdSNormal.slope (m/2) (l/2) y - 4*(1-(1+h)*y) =
      -4*(m+1-(l+h+(m+1))*y) := by
  have a := hy.1.ne'
  have b := (sub_pos.mpr hy.2).ne'
  unfold AdSNormal.slope
  field_simp
  ring

theorem conjugate_angular (h m l : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    latitude h m l (fun t => powers (m/2) (l/2) t * u t) y =
      powers (m/2) (l/2) y * (jacobi (m+1) (l+h) u y - h^2 * u y) := by
  rw [latitude,second _ _ hu hy,first _ _ (hu.differentiable (by norm_num) y) hy,jacobi]
  have c := potential h m l hy
  unfold eigen at c
  unfold eigen
  linear_combination powers (m/2) (l/2) y * u y * c +
    powers (m/2) (l/2) y * deriv u y * drift h m l hy

theorem angular_eigen (h m l : ℝ) (hm : 0 ≤ m) (j : ℕ) (hy : y ∈ Ioo (0:ℝ) 1) :
    latitude h m l (angular h m l j) y =
      eigen h (m+l+2*j) * angular h m l j y := by
  unfold angular
  rw [conjugate_angular _ _ _ (poly_smooth _ _ _) hy,poly_eigen (by linarith)]
  unfold freq eigen
  ring

end
end Theory.KaluzaKlein
