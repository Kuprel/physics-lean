import FromAxioms.ScalarField
import FromAxioms.MassiveScalar
import FromAxioms.MassiveSpinorField
import FromAxioms.PhotonVacuum
import FromAxioms.TaggedReadings

/-!
# The four calculated contractions in the tagged exchange experiment

Each channel selects the actual mode integral. In particular the
spinor sign is fixed before the exchange convention is tested.
-/
namespace FromAxioms.ModeReadings
noncomputable section
open SourceNode SpinStatistics PremiseLinks FieldLocality PulseCausality

inductive Channel : ℂ → ℂ → Type
  | massless (κ b : ℂ) : Channel κ b
  | scalar (m : ℝ) (κ b : ℂ) : Channel κ b
  | spinor (m : ℝ) (hm : 0 < m) (i : Fin 2) (κ b : ℂ) : Channel κ b
  | photon : Channel 1 1

variable {κ l : ℂ}

def signal : Channel κ l → ℝ → (Fin 4 → ℝ) → ℂ
  | .massless a b => ScalarField.C a b
  | .scalar m a b => MassiveScalar.C m a b
  | .spinor _ hm i a b => fun ζ => MassiveSpinorField.C hm a b ζ i
  | .photon => PhotonVacuum.C

def kernel : Channel κ l → (Fin 4 → ℝ) → ℂ
  | .massless _ _ => ScalarField.D
  | .scalar m _ _ => MassiveScalar.D m
  | .spinor m _ _ _ _ => MassiveSpinorField.D m
  | .photon => PhotonVacuum.D

def sign : Channel κ l → ℝ
  | .spinor _ _ _ _ _ => -1
  | _ => 1

variable (q : Channel κ l) {ζ : ℝ}

theorem calculated (w : κ ≠ 0 ∨ l ≠ 0) :
    GivenField (signal q ζ) (kernel q) κ l (sign q) ζ := by
  cases q with
  | massless => exact ScalarField.given_field κ l w ζ
  | scalar m => exact MassiveScalar.given_field m κ l w ζ
  | spinor m hm i => exact MassiveSpinorField.given_field hm κ l w ζ i
  | photon => exact PhotonVacuum.given_field ζ

theorem invariant (B : SpinFrame.Frame) (h : IsFrameChange B) (x) :
    kernel q (B.mulVec x) = kernel q x := by
  cases q with
  | massless _ _ => exact ScalarField.invariant B h x
  | scalar m _ _ => exact MassiveScalar.invariant m B h x
  | spinor m _ _ _ _ => exact MassiveSpinorField.invariant m B h x
  | photon => exact PhotonVacuum.invariant B h x

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {R : Experiment Frame Site Link} {K : Controls Site G} {Ω : H}

theorem free_field_modes (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : A19.taggedPulses R K Ω (kernel q) κ l (sign q) ζ) :
    GivenField (signal q ζ) (kernel q) κ l (sign q) ζ ∧
      ∀ c, Realizes R K Ω c ζ (signal q ζ) := by
  have mode := calculated q (ζ := ζ) w
  exact ⟨mode,TaggedReadings.realizes R K Ω lab mode⟩

theorem exchange (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : A19.taggedPulses R K Ω (kernel q) κ l (sign q) ζ)
    (forward : A20 R.dt) (record : A20.field R K) (speed : A21 R.dt R.dist)
    (hz : ζ = 1 ∨ ζ = -1) :
    Microcausal (signal q ζ) ∧ ζ * sign q = -1 ∧ ‖κ‖ = ‖l‖ := by
  apply TaggedReadings.exchange R K Ω lab forward record speed (free_field_modes q w lab).1
    (fun B hb _ _ => invariant q B hb) _ hz
  cases q <;> simp [sign]

end
end FromAxioms.ModeReadings
