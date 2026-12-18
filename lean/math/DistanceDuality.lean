import math.PhotonFluid

/-!
# Distance duality in Robertson–Walker geometry

Use comoving endpoints and a ray bundle with nonzero transverse comoving
radius R (the absolute value of Sₖ(χ)). In conformal time the interval
between emission and arrival is fixed. Differentiate that assertion to
count successive arrivals. The energy per quantum and the arrival rate
each contribute one power of the scale factor.
-/
namespace Theory.DistanceDuality
open Real Set Filter Topology
noncomputable section

/-- A constant conformal flight time determines the dilation of a short pulse.
Only the two endpoint derivatives of conformal time are needed. -/
theorem dilation {η arrival a : ℝ → ℝ} {e χ : ℝ}
    (he : 0 < a e) (ho : 0 < a (arrival e))
    (d₁ : HasDerivAt η (1 / a e) e)
    (d₂ : HasDerivAt η (1 / a (arrival e)) (arrival e))
    (smooth : DifferentiableAt ℝ arrival e)
    (path : ∀ᶠ s in 𝓝 e, η (arrival s) - η s = χ) :
    deriv arrival e = a (arrival e) / a e := by
  have h := ((d₂.comp e smooth.hasDerivAt).sub d₁).unique
    ((hasDerivAt_const e χ).congr_of_eventuallyEq path)
  rw [sub_eq_zero] at h
  field_simp at h ⊢
  linarith

/-- Proper transverse size divided by observed angle. -/
def angular (ae R angle : ℝ) := (ae * R * angle) / angle

/-- Energy received per observer time per area for an isotropic source.
N counts emitted photons per unit source time. -/
def flux (N h ωo stretching ao R : ℝ) :=
  (N / stretching) * (h * ωo) / (4 * π * (ao * R)^2)

def luminosityDistance (lum f : ℝ) := √(lum / (4 * π * f))

def z (ωe ωo : ℝ) := ωe / ωo - 1

theorem reciprocity {ae ao R angle N h ωe ωo stretching : ℝ}
    (he : 0 < ae) (ho : 0 < ao) (hr : 0 < R) (ha : 0 < angle)
    (hn : 0 < N) (hh : 0 < h) (hw : 0 < ωe)
    (frequency : ωo = ωe * (ae / ao)) (pulse : stretching = ao / ae) :
    1 + z ωe ωo = ao / ae ∧
    luminosityDistance (N * (h * ωe)) (flux N h ωo stretching ao R) =
      (1 + z ωe ωo)^2 * angular ae R angle := by
  have hz : 1 + z ωe ωo = ao / ae := by
    rw [z, frequency, add_sub_cancel]
    field_simp
  refine ⟨hz, ?_⟩
  rw [hz, angular, mul_div_cancel_right₀ _ ha.ne', luminosityDistance,
    flux, frequency, pulse, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  field_simp

/-- Redshift and distance duality for the same null trajectory. -/
theorem distances {a t ω v2 η arrival : ℝ → ℝ} {u v c R angle N h χ : ℝ}
    (hc : 0 < c) (ha : ∀ s ∈ uIcc u v, 0 < a (t s))
    (dt : ∀ s ∈ uIcc u v, HasDerivAt t (ω s) s)
    (da : ∀ s ∈ uIcc u v, DifferentiableAt ℝ a (t s))
    (null : ∀ s ∈ uIcc u v, a (t s)^2 * v2 s = c^2 * ω s^2)
    (geodesic : ∀ s ∈ uIcc u v,
      HasDerivAt ω (-a (t s) * deriv a (t s) * v2 s / c^2) s)
    (endpoint : arrival (t u) = t v)
    (d₁ : HasDerivAt η (1 / a (t u)) (t u))
    (d₂ : HasDerivAt η (1 / a (t v)) (t v))
    (smooth : DifferentiableAt ℝ arrival (t u))
    (path : ∀ᶠ s in 𝓝 (t u), η (arrival s) - η s = χ)
    (hr : 0 < R) (hang : 0 < angle) (hn : 0 < N) (hh : 0 < h) (hw : 0 < ω u) :
    1 + z (ω u) (ω v) = a (t v) / a (t u) ∧
    luminosityDistance (N * (h * ω u))
        (flux N h (ω v) (deriv arrival (t u)) (a (t v)) R) =
      (1 + z (ω u) (ω v))^2 * angular (a (t u)) R angle := by
  have he := ha u left_mem_uIcc
  have ho := ha v right_mem_uIcc
  apply reciprocity he ho hr hang hn hh hw (PhotonFluid.redshift hc ha dt da null geodesic)
  rw [← endpoint] at ho d₂ ⊢
  exact dilation he ho d₁ d₂ smooth path

end
end Theory.DistanceDuality
