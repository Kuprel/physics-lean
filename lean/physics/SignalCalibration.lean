import math.SignalCalibration
import physics.PhotonSource

namespace Theory.SignalCalibration
noncomputable section
open Axioms SignalAccess Causality Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  {c : ℝ} {p q : V × ℝ}

theorem missing_direction :
    PhotonSource.physics 1 ∧ ((1,1) : ℝ × ℝ) ∈ rightRay ∧
    (∀ x ∈ rightRay, ∀ y ∈ rightRay, x+y ∈ rightRay) ∧
    (∀ x ∈ rightRay, ∀ t : ℝ, 0 ≤ t → t • x ∈ rightRay) ∧
    (∀ x ∈ rightRay, ‖x.1‖ ≤ (1:ℝ) * x.2) ∧
    Accessible 1 (0 : ℝ × ℝ) (-1,1) ∧ ((-1,1) : ℝ × ℝ) ∉ rightRay :=
  ⟨PhotonSource.light_mode_undetermined.2.1,rightRay_missing_direction⟩

section Frames
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  (chart : F → E × ℝ ≃ E × ℝ)
  (prob : F → ((E × ℝ) × (E × ℝ)) → Unit → ℝ)

/-- Invertibility comes from using charts of the same event set. A20
supplies preservation and reflection of the calibrated order. -/
theorem frames (frameAgreement : A20 prob)
    (clock : ∀ i p q, prob i (p,q) () = 1 ↔ Relay (Flash 1) (chart i p) (chart i q))
    (i j : F) : CausalCone.CausalAuto ((chart i).symm.trans (chart j)) :=
  (causal_iff_certain chart prob clock i j).mpr fun p q =>
    (congrArg (· = 1) (frameAgreement i j (p,q) ())).to_iff
end Frames

/-- With nonbinary readings the two charts can agree on every relay
and disagree about other probabilities. Both are identity charts. -/
theorem causal_without_agreement :
    ∃ data : Bool → ((ℝ × ℝ) × (ℝ × ℝ)) → Unit → ℝ,
      (∀ i t, data i t () ∈ Icc (0:ℝ) 1) ∧
      (∀ i p q, data i (p,q) () = 1 ↔ Relay (Flash 1) p q) ∧
      ¬ A20 data := by
  classical
  let data := fun (i : Bool) (t : (ℝ × ℝ) × (ℝ × ℝ)) (_ : Unit) =>
    if Relay (Flash 1) t.1 t.2 then (1 : ℝ) else if i then 1/2 else 0
  refine ⟨data,?_,?_,?_⟩
  · intro i t
    unfold data
    split_ifs <;> norm_num
  · intro i p q
    cases i <;> by_cases h : Relay (Flash 1) p q <;> norm_num [data,h]
  · intro h
    have eq := h true false (0,0) ()
    norm_num [data,relay_iff one_pos,BeforeC] at eq

/-- Constant protocol data give no calibration of a proposed event map. -/
theorem reversed :
    PhotonSource.physics 1 ∧ ∃ f : ℝ × ℝ ≃ ℝ × ℝ, ¬ CausalCone.CausalAuto f :=
  ⟨PhotonSource.light_mode_undetermined.2.1,negation_reverses_time⟩
end
end Theory.SignalCalibration
