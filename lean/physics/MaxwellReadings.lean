import math.MaxwellOperators
import physics.ExperimentalConditions

/-! # From a common photon calibration to the polynomial field -/
namespace Theory.MaxwellReadings
noncomputable section
open Matrix SpinFrame MaxwellModes FieldPolynomials PhotonField SpinPoincare ExperimentalConditions
open scoped SchwartzMap

theorem maxwell {D : Detector} (h : PhotonReadings D) :
    (∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
      matrixAt f b x) ∧
    (∀ f, divergence f → strengthField D f = 0) ∧
    (∀ g f p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p)) ∧
    (∀ f g, separated f g → Commute (strengthField D f) (strengthField D g)) ∧
    (∀ b : Bool, ∃ f g, D.emit f (!b) = 0 ∧
      vacuum (strengthField D g (strengthField D f 1)) ≠ 0) := by
  refine ⟨h.strength,fun f => source_free (h.emission f) (h.absorption f),
    fun g f => covariance (h.outgoing g f) (h.incoming g f),?_,
    active_helicity D h.emission h.absorption⟩
  intro f k sep
  obtain ⟨r,supp,lim⟩ := h.wave f k
  exact locality (r := r) (fun n => Filter.Eventually.of_forall (supp n)) lim sep

end
end Theory.MaxwellReadings
