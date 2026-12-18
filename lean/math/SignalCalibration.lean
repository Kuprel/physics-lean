import math.SignalAccess
import math.PhotonSource

/-!
# Signal access and changes of inertial coordinates

A speed bound is an inclusion. Saturation in every direction, plus
relaying, gives the reverse inclusion. Frame agreement transfers the order when
the same event pair can be tested by the two coordinate systems.
-/
namespace Theory.SignalCalibration
noncomputable section
open SignalAccess Causality Set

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
end
end Theory.SignalCalibration
