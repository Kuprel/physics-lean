import math.PhotonLocality
import physics.Axioms
import physics.ExperimentalConditions

/-! # From a common photon calibration to the polynomial field -/
namespace Theory.MaxwellReadings
noncomputable section
open Matrix SpinFrame MaxwellModes FieldPolynomials PhotonField SpinPoincare ExperimentalConditions
open scoped SchwartzMap

/-- This conclusion needs only spin transport of the tests. -/
theorem spacetime_action {D : Detector} (tests : E106 D) :
    ∃! action : Ordinary →* (Test ≃ₗ[ℂ] Test), ∀ g, action (projection g) = D.change g :=
  CovariantTests.descends (ρ := D.change) tests

/-- Compare the same bounded binary experiment in each frame. The mode
laws are consequences of that comparison. -/
theorem mode_laws {D : Detector} (frames : Axioms.A20 (frameReadout D))
    (g : Lifted) (f : Test) :
    D.emit (D.change g f) = D.carry g (D.emit f) ∧
      ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v :=
  recover_modes frames g f

theorem photon_moments {D : Detector} (frames : Axioms.A20 (frameReadout D))
    (g : Lifted) (l : List Test) :
    correlation D (l.map (D.change g)) = correlation D l :=
  invariant_of_readout frames g l

/-- The comparison is equivalent to covariance of the whole polynomial
field. Its readouts compare superpositions of the vacuum and one mode. -/
theorem photon_covariance_iff {D : Detector} :
    Axioms.A20 (frameReadout D) ↔ ∀ g f p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p) :=
  frameReadout_iff D

theorem spacelike_correlations {D : Detector} {f k : Test}
    (out : E104 D) (incoming : E105 D) (sep : separated f k)
    (p l : List Test) : correlation D (p ++ f :: k :: l) = correlation D (p ++ k :: f :: l) :=
  swap_iff.mpr (commute_of_maps (launch_iff.mp out) (receive_iff.mp incoming) sep) p l

theorem real_pairing {D : Detector} (out : E104 D) (incoming : E105 D) : RealPairing D :=
  pairing_eq (launch_iff.mp out) (receive_iff.mp incoming)

theorem photon_vacuum {D : Detector} (out : E104 D) (incoming : E105 D) :
    (∀ l, (photonState D).W l = correlation D (l.map Subtype.val)) ∧
      ∃ u : realTests, 0 < ((photonState D).W [u,u]).re :=
  reconstruct (launch_iff.mp out) (receive_iff.mp incoming)

/-- The unitary action on vacuum states follows from the two-point integral.
No comparison between independently measured mode transports is needed. -/
theorem photon_unitaries {D : Detector} (out : E104 D) (incoming : E105 D)
    (tests : E106 D) :
    ∃ U : Ordinary →* ((model D).F ≃ₗᵢ[ℂ] (model D).F),
      (∀ a, U a (WightmanDomain.Ω (model D)).val = (WightmanDomain.Ω (model D)).val) ∧
      ∀ (g : Lifted) (l : List realTests),
        U (projection g) ((model D).j (WightmanDomain.ket l)) =
          (model D).j (WightmanDomain.ket (l.map (frameTest tests g))) :=
  vacuum_unitary (launch_iff.mp out) (receive_iff.mp incoming) (action_iff.mp tests)

theorem maxwell {D : Detector} (h : PhotonReadings D) :
    (∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
      matrixAt f b x) ∧
    (∀ f, divergence f → strengthField D f = 0) ∧
    (∀ g f p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p)) ∧
    (∀ f g, separated f g → Commute (strengthField D f) (strengthField D g)) ∧
    (∀ b : Bool, ∃ f g, D.emit f (!b) = 0 ∧
      vacuum (strengthField D g (strengthField D f 1)) ≠ 0) := by
  exact ⟨h.strength,fun f => source_free (h.emission f) (h.absorption f),
    (frameReadout_iff D).mp h.frames,
    fun _ _ => commute_of_maps (launch_iff.mp h.emission) (receive_iff.mp h.absorption),
    active_helicity D h.emission h.absorption⟩

end
end Theory.MaxwellReadings
