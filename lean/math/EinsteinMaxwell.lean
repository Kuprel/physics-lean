import math.NullRadiation
import math.EinsteinWaveProfile
import math.MaxwellAction

/-!
# Smooth, fully coupled Einstein–Maxwell waves

Choose two arbitrary smooth gravitational polarizations p and q and
two arbitrary smooth electromagnetic profiles a and b. The potential
fixes the Maxwell stress. Its trace-free null form determines the radial
correction to the wave metric. The harmonic gravitational part is free.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Curvature Matrix
open AntiDeSitter (coord coord_deriv)

variable (a b : Profile)

/-- A potential with only a du component. -/
def potential : Fin 4 → SmoothFn 4 :=
  ![-(a.field 0 * coord 2 + b.field 0 * coord 3),0,0,0]

def intensity : SmoothFn 4 := a.field 0 ^ 2 + b.field 0 ^ 2

theorem strength :
    Maxwell.fieldStrength (smoothD 4) (potential a b) = radiation (a.field 0) (b.field 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [potential, radiation, Derivation.leibniz, Profile.partial_field, coord_deriv]

theorem strength_gauge (χ : SmoothFn 4) :
    Maxwell.fieldStrength (smoothD 4) (potential a b + Maxwell.grad (smoothD 4) χ) =
      radiation (a.field 0) (b.field 0) := by
  rw [Maxwell.gauge_invariant _ (smoothD_commuting 4), strength]

theorem transverse_const (i : Fin 4) (hi : i ≠ 0) :
    smoothD 4 i (intensity a b) = 0 := by
  simp [intensity, Derivation.leibniz_pow, Profile.partial_field, Ne.symm hi]

def radial : SmoothFn 4 := intensity a b * (coord 2^2 + coord 3^2)

private theorem two (i : Fin 4) : smoothD 4 i 2 = 0 := by
  rw [show (2 : SmoothFn 4) = 1 + 1 by norm_num, map_add]
  simp

theorem radial_hessian (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    smoothD 4 i (smoothD 4 j (radial a b)) =
      if i = j then 2 * intensity a b else 0 := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp [radial, Derivation.leibniz, Derivation.leibniz_pow, transverse_const a b 2 (by decide),
      transverse_const a b 3 (by decide), coord_deriv, two] <;> ring

variable (p q : Profile) (κ : ℝ)

def coupled : Wave (SmoothFn 4) where
  δ := smoothD 4
  commute := smoothD_commuting 4
  H := shape p q - (κ/4) • radial a b
  parallel := by
    have h : smoothD 4 1 (shape p q) = 0 := (plane p q).parallel
    simp [h, radial, Derivation.leibniz, Derivation.leibniz_pow, coord_deriv,
      transverse_const a b 1 (by decide)]

theorem poisson :
    -(coupled a b p q κ).laplacian = κ • intensity a b := by
  simp only [laplacian, coupled, map_sub, Derivation.map_smul, second_x, second_y,
    radial_hessian a b 2 2 (.inl rfl) (.inl rfl), radial_hessian a b 3 3 (.inr rfl) (.inr rfl),
    ite_true]
  rw [two_mul (intensity a b)]
  module

/-- Every choice of gauge gives the same Einstein equation. -/
theorem coupled_equation (χ : SmoothFn 4) :
    let W := coupled a b p q κ
    let F := Maxwell.fieldStrength W.δ (potential a b + Maxwell.grad W.δ χ)
    W.patch.Equation 0 κ (Maxwell.stress W.patch.g W.patch.inv F) := by
  let W := coupled a b p q κ
  change W.patch.Equation 0 κ (Maxwell.stress (metric W.H) (inverse W.H)
    (Maxwell.fieldStrength (smoothD 4) (potential a b + Maxwell.grad (smoothD 4) χ)))
  rw [strength_gauge, W.einstein_maxwell]
  exact ⟨rfl,poisson a b p q κ⟩

/-- No electric current is required for this wave. -/
theorem source_free (χ : SmoothFn 4) :
    let W := coupled a b p q κ
    let F := Maxwell.fieldStrength W.δ (potential a b + Maxwell.grad W.δ χ)
    Maxwell.current W.δ W.patch.connection W.patch.inv F = 0 := by
  let W := coupled a b p q κ
  change Maxwell.current W.δ W.patch.connection (inverse W.H)
    (Maxwell.fieldStrength (smoothD 4) (potential a b + Maxwell.grad (smoothD 4) χ)) = 0
  rw [strength_gauge, W.radiation_current]
  · ext i
    fin_cases i <;> simp [W,coupled,Profile.partial_field]
  · simp [W,coupled,Profile.partial_field]
  · simp [W,coupled,Profile.partial_field]

end
end Theory.EinsteinGeometry.Wave
