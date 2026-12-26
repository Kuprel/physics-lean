import math.PalatiniVariation
import math.SphericalVacuum

/-!
# Tests of the same metric variation at weak and strong field

On a plane wave where quadratic corrections vanish, local stationarity
is exactly the spin-two equation. In the spherical vacuum sector it
forces the mass parameter to be constant and locates the zero of the
lapse. The volume element is constructed in the spherical chart.
-/
namespace Theory.GravityActionLinks
open Matrix Curvature FirstOrderAction PalatiniVariation
noncomputable section

theorem weak_iff (k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ i j, H i j = H j i) (s : FirstOrder) (hs : IsUnit s)
    (hv : Volume (waveD k) (waveConnection k H) s) (κ : ℝ)
    (T : Mat 4 FirstOrder) (hT : Tᵀ = T) :
    Stationary (waveD k) (waveConnection k H) (waveMetric H) (waveInverse H) s 0 κ T ↔
    ∀ i j, (1 / 2 * Forces.candidate 1 (-1) 1 (-1) 1 k H i j) • cosWave = (κ • T) i j := by
  have hw := firstOrder_weakWave k H hH
  have z {A : Type} [CommRing A] (M N : Mat 4 A) : M + (0 : A) • N = M := by
    rw [zero_smul, add_zero]
  rw [equation _ _ _ _ s hw.commuting hw.metric_symm hw.inverse hw.torsion_free
    hw.compatible hs hv 0 κ T hT, z, ← Matrix.ext_iff]
  simp only [firstOrder_einstein_eq_candidate k H hH]

open SphericalVacuum Schwarzschild

def vol : SmoothFn 4 := R^2 * sine

theorem vol_unit : IsUnit vol :=
  (IsUnit.of_mul_eq_one U (ingoing_smooth_chart 0).radius_unit).pow 2 |>.mul
    (IsUnit.of_mul_eq_one coshFn sine_mul_coshFn)

private theorem volume_general {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (f q r u s co v : A)
    (hc : Chart 0 r u s co v δ) (hf : ∀ i, δ i f = if i = 1 then 2*q else 0) :
    Volume δ (leviCivita δ (metricF f r s) (inverseF f u v)) (r^2 * s) := by
  rw [connection δ f q r u s co v hc hf]
  have hu := hc.radius_unit
  have hs := hc.sine_unit
  intro i
  fin_cases i <;> simp [Derivation.leibniz,Derivation.leibniz_pow,hc.radius,
    hc.sine,symbols,Matrix.trace,Fin.sum_univ_four] <;> grind

theorem volume (F Q : SmoothFn 4) (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0) :
    Volume frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn)) vol := by
  have hc : Chart 0 R U sine cosine coshFn frame := by
    simpa [constFn,R,U] using ingoing_smooth_chart 0
  exact volume_general frame F Q R U sine cosine coshFn hc radial

theorem spherical_iff (F Q : SmoothFn 4) (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0) :
    Stationary frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
      (metricF F R sine) (inverseF F U coshFn) vol 0 1 0 ↔ vacuum F := by
  have hc : Chart 0 R U sine cosine coshFn frame := by
    simpa [constFn,R,U] using ingoing_smooth_chart 0
  have hg := metric_symmetry F R sine
  have hi := SphericalVacuum.inverse F R U sine coshFn hc.radius_unit hc.sine_unit
  rw [equation _ _ _ _ _ frame_commuting hg hi (leviCivita_torsion_free _ _ _ hg)
    (leviCivita_compatible _ _ _ hg hi) vol_unit (volume F Q radial) _ _ _ transpose_zero,
    zero_smul,add_zero,smul_zero]
  rfl

theorem radius_from_action (F Q : SmoothFn 4)
    (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0)
    (action : Stationary frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
      (metricF F R sine) (inverseF F U coshFn) vol 0 1 0) :
    ∃ m : ℝ, ∀ x, F.val x = 0 ↔ R.val x = 2 * m :=
  horizon F Q radial ((spherical_iff F Q radial).mp action)

end
end Theory.GravityActionLinks
