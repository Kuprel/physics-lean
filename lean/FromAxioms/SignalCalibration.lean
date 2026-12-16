import FromAxioms.SignalAccess
import FromAxioms.PhotonSource

/-!
# Signal access and changes of inertial coordinates

A speed bound is an inclusion. Saturation in every direction, plus
relaying, gives the reverse inclusion. A19 transfers the order when
the same event pair can be tested by the two coordinate systems.
-/
namespace FromAxioms.SignalCalibration
noncomputable section
open SourceNode SignalAccess Causality Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  {c : ℝ} {p q : V × ℝ}

def Accessible (c : ℝ) (p q : V × ℝ) : Prop :=
  p = q ∨ Flash c p q ∨ Relay (Flash c) p q

/-- Include the zero displacement and the lightlike boundary. -/
theorem cone (hc : 0 < c) :
    Accessible c p q ↔ ‖(q-p).1‖ ≤ c * (q-p).2 := by
  rw [Accessible,flash_iff,relay_iff hc,BeforeC]
  constructor
  · rintro (rfl | ⟨_,e⟩ | h)
    · simp
    · exact e.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | eq
    · exact Or.inr (Or.inr h)
    by_cases ht : 0 < (q-p).2
    · exact Or.inr (Or.inl ⟨ht,eq⟩)
    have hz : (q-p).2 = 0 :=
      le_antisymm (le_of_not_gt ht) (nonneg_of_mul_nonneg_right
        (eq ▸ norm_nonneg (q-p).1) hc)
    have he : (q-p).1 = 0 := norm_eq_zero.mp (by rw [eq,hz,mul_zero])
    exact Or.inl (sub_eq_zero.mp (show q-p = 0 from Prod.ext he hz)).symm

/-- All nonnegative concatenations and rescalings of a unit rightward
trip stay on the rightward ray. The speed bound is attained. -/
def rightRay : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.1 = p.2}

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

/-- Invertibility comes from using charts of the same event set. A19
supplies preservation and reflection of the calibrated order. -/
theorem frames (a19 : A19 prob)
    (clock : ∀ i p q, prob i (p,q) () = 1 ↔ Relay (Flash 1) (chart i p) (chart i q))
    (i j : F) : CausalCone.CausalAuto ((chart i).symm.trans (chart j)) := by
  intro p q
  have same := a19 i j ((chart i).symm p,(chart i).symm q) ()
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
end FromAxioms.SignalCalibration
