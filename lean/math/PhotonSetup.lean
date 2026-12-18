import math.PhotonLaunch
import math.MaxwellOperators

/-!
# The free polynomial Maxwell field

The carry map is kept arbitrary here. Emission, absorption, the field
equations and every vacuum moment are independent of that choice.
The test action is the canonical transformation on spacetime tests.
-/
namespace Theory.MaxwellReadings
noncomputable section
open FieldPolynomials PhotonField SpinPoincare
open scoped InnerProductSpace

abbrev Carry := Lifted →* (One ≃ₗ[ℂ] One)

def setup (C : Carry) : Detector := ⟨launch,receive,testAction,C⟩

theorem setup_eq {D : Detector} :
    (D.emit = launch ∧ D.absorb = receive ∧ D.change = testAction) ↔ D = setup D.carry := by
  cases D
  simp [setup]

theorem field_eq {D : Detector} (e : D.emit = launch) (a : D.absorb = receive)
    (C : Carry) : strengthField D = strengthField (setup C) := by
  apply LinearMap.ext
  intro f
  change field (D.absorb f) (D.emit f) = field (receive f) (launch f)
  rw [e,a]

theorem correlation_eq {D : Detector} (e : D.emit = launch) (a : D.absorb = receive)
    (C : Carry) (l : List Test) : correlation D l = correlation (setup C) l := by
  rw [wick,wick,e,a]
  rfl

theorem pairing_eq {D : Detector} (e : D.emit = launch) (a : D.absorb = receive) :
    RealPairing D :=
  inner_real (launch_iff.mpr e) (receive_iff.mpr a)

theorem reconstruct {D : Detector} (e : D.emit = launch) (a : D.absorb = receive) :
    (∀ l, (photonState D).W l = correlation D (l.map Subtype.val)) ∧
      ∃ u : realTests, 0 < ((photonState D).W [u,u]).re := by
  obtain ⟨f,k,_,h⟩ := detectable D (launch_iff.mpr e) (receive_iff.mpr a) true
  exact ⟨reconstruction_iff.mpr (pairing_eq e a),
    nontrivial_state (f := f) (fun p => h (by rw [p,map_zero]))⟩

variable (C : Carry)

theorem setup_free (f : Test) (h : divergence f) : strengthField (setup C) f = 0 :=
  source_free (launch_value f) (receive_value f) h

theorem setup_helicity (b : Bool) : ∃ f k, launch f (!b) = 0 ∧
    vacuum (strengthField (setup C) k (strengthField (setup C) f 1)) ≠ 0 :=
  active_helicity (setup C) launch_value receive_value b

theorem setup_vacuum :
    (∀ l, (photonState (setup C)).W l = correlation (setup C) (l.map Subtype.val)) ∧
      ∃ u : realTests, 0 < ((photonState (setup C)).W [u,u]).re :=
  reconstruct rfl rfl

end
end Theory.MaxwellReadings
