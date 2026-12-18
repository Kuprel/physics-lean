import math.GramSymmetry
import math.PhotonCovariance

/-!
# A fully specified frame-covariant free photon field

The action on the emitted modes descends to ordinary spacetime motions.
Extend it by the identity on their orthogonal complement. This constructs
a carry map and proves the interference comparison for this particular
mathematical field. An independently measured device still needs to be
identified with the model before transferring that assertion to it.
-/
namespace Theory.MaxwellReadings
noncomputable section
open SpinPoincare PhotonField FieldPolynomials
open scoped InnerProductSpace

def ordinaryAction : Ordinary →* (Test ≃ₗ[ℂ] Test) :=
  Classical.choose covariant.descends.exists

theorem ordinary_action (g : Lifted) : ordinaryAction (projection g) = testAction g :=
  Classical.choose_spec covariant.descends.exists g

theorem implements_packet :
    ∃! U : Ordinary →* (Modes ≃ₗᵢ[ℂ] Modes),
      GramSymmetry.Implements packet (fun t => ordinaryAction t) U := by
  apply GramSymmetry.extend
  · intro f
    rw [map_one]
    rfl
  · intro g k f
    rw [map_mul]
    rfl
  · intro u f k
    obtain ⟨g,rfl⟩ := SpinPoincare.onto u
    rw [ordinary_action]
    exact (packet_invariant g f k).symm

def modeAction : Ordinary →* (Modes ≃ₗᵢ[ℂ] Modes) := Classical.choose implements_packet.exists

theorem mode_implements : GramSymmetry.Implements packet (fun t => ordinaryAction t) modeAction :=
  Classical.choose_spec implements_packet.exists

theorem mode_packet (g : Lifted) (f : Test) :
    modeAction (projection g) (packet f) = packet (testAction g f) := by
  simpa only [ordinary_action] using mode_implements.1 (projection g) f

def carry : Carry where
  toFun g := let E := WithLp.linearEquiv 2 ℂ One
             (E.symm.trans (modeAction (projection g)).toLinearEquiv).trans E
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change WithLp.ofLp (modeAction (projection 1) (WithLp.toLp 2 x)) = x
    rw [map_one,map_one]
    rfl
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    change WithLp.ofLp (modeAction (projection (g*k)) (WithLp.toLp 2 x)) = _
    rw [map_mul,map_mul]
    rfl

def photon : Detector := setup carry

theorem emission_transport (g : Lifted) (f : Test) :
    photon.emit (photon.change g f) = photon.carry g (photon.emit f) :=
  congrArg WithLp.ofLp (mode_packet g f).symm

theorem absorption_transport (g : Lifted) (f : Test) (x : One) :
    photon.absorb (photon.change g f) (photon.carry g x) = photon.absorb f x := by
  change probe (launch (adjointTest (testAction g f))) (carry g x) =
    probe (launch (adjointTest f)) x
  rw [probe_apply,probe_apply]
  change ⟪packet (adjointTest (testAction g f)),modeAction (projection g) (WithLp.toLp 2 x)⟫_ℂ =
    ⟪packet (adjointTest f),WithLp.toLp 2 x⟫_ℂ
  rw [← covariant.adjoint,← mode_packet,LinearIsometryEquiv.inner_map_map]

theorem frame_covariance (g : Lifted) (f : Test) (p : PhotonField.State) :
    transform photon g (strengthField photon f p) =
      strengthField photon (photon.change g f) (transform photon g p) :=
  covariance_iff.mpr ⟨emission_transport g f,absorption_transport g f⟩ p

theorem interference (g k : Lifted) (q b) :
    frameReadout photon g q b = frameReadout photon k q b :=
  (frameReadout_iff photon).mpr frame_covariance g k q b

theorem photon_equations (f : Test) (hf : divergence f) : strengthField photon f = 0 :=
  setup_free carry f hf

theorem both_helicities (b : Bool) : ∃ f k, photon.emit f (!b) = 0 ∧
    vacuum (strengthField photon k (strengthField photon f 1)) ≠ 0 := setup_helicity carry b

theorem ordered_vacuum (g : Lifted) (l : List Test) :
    correlation photon (l.map (photon.change g)) = correlation photon l :=
  moment_invariant rfl rfl rfl g l

end
end Theory.MaxwellReadings
