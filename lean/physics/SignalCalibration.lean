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
    Accessible 1 (0 : ℝ × ℝ) (-1,1) ∧ ((-1,1) : ℝ × ℝ) ∉ rightRay := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,⟨zero_le_one,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact ⟨add_nonneg hx.1 hy.1,congrArg₂ (· + ·) hx.2 hy.2⟩
  · intro x hx t ht
    exact ⟨mul_nonneg ht hx.1,congrArg (t * ·) hx.2⟩
  · intro x hx
    rw [hx.2,Real.norm_of_nonneg hx.1,one_mul]
  · rw [cone one_pos]
    norm_num
  · norm_num [rightRay]

section Frames
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  (chart : F → E × ℝ ≃ E × ℝ)
  (prob : F → ((E × ℝ) × (E × ℝ)) → Unit → ℝ)

/-- Invertibility comes from using charts of the same event set. A22
supplies preservation and reflection of the calibrated order. -/
theorem frames (a18 : A22 prob)
    (clock : ∀ i p q, prob i (p,q) () = 1 ↔ Relay (Flash 1) (chart i p) (chart i q))
    (i j : F) : CausalCone.CausalAuto ((chart i).symm.trans (chart j)) := by
  intro p q
  have same := a18 i j ((chart i).symm p,(chart i).symm q) ()
  have iff := (clock i _ _).symm.trans
    ((congrArg (· = 1) same).to_iff.trans (clock j _ _))
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,relay_iff one_pos,BeforeC,one_mul,
    CausalCone.Before] using iff
end Frames

/-- Constant protocol data give no calibration of a proposed event map. -/
theorem reversed :
    PhotonSource.physics 1 ∧ ∃ f : ℝ × ℝ ≃ ℝ × ℝ, ¬ CausalCone.CausalAuto f := by
  let f : ℝ × ℝ ≃ ℝ × ℝ := Equiv.neg _
  refine ⟨PhotonSource.light_mode_undetermined.2.1,f,fun h => ?_⟩
  have hh := (h 0 (0,1)).mp (by norm_num [CausalCone.Before])
  norm_num [f,CausalCone.Before] at hh
end
end Theory.SignalCalibration
