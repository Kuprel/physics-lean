import math.NonzeroWaves
import math.SaturatedModes

/-!
# Reading energy and charge from the waves

The two translations are an AdS time translation and an internal
rotation. Their simultaneous fixed modes can be tested pointwise on
the open chart.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal

def move (s u : ℝ) (p : Point) : Point :=
  ((p.1.1,s+p.1.2.1,p.1.2.2),(p.2.1,u+p.2.2.1,p.2.2.2))

theorem move_inside (s u : ℝ) (p : Point) : Inside (move s u p) ↔ Inside p := Iff.rfl

theorem phase_sum (a s t : ℝ) : phase a (s+t) = phase a s * phase a t := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem reading (i : Label) (p : Point) (s u : ℝ) :
    scalar i (move s u p) = phase (energy i) s * turn (charge i) u * scalar i p := by
  have e : (energy i:ℝ) = 2*i.radial + deg3 i.outer + (dimension i:ℝ) := by
    unfold energy
    push_cast
    rfl
  simp only [move,scalar,wave,globalMode,five,product,turn,charge,phase_sum,e]
  ring

theorem phase_faithful {a b : ℝ} (e : ∀ t, phase a t = phase b t) : a = b := by
  have h := phase_d a 0
  rw [show phase a = phase b from funext e] at h
  have c := h.unique (phase_d b 0)
  have z := mul_right_cancel₀ (show phase b 0 ≠ 0 from Complex.exp_ne_zero _) c
  exact Complex.ofReal_injective (neg_injective (mul_right_cancel₀ Complex.I_ne_zero z))

theorem co_rotation (i : Label) (p : Point) (s : ℝ) :
    scalar i (move s s p) = phase ((energy i:ℝ)-charge i) s * scalar i p := by
  rw [reading,turn,phase,phase,phase,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 2
  ring

theorem fixed_iff (i : Label) :
    (∀ p, Inside p → ∀ s, scalar i (move s s p) = scalar i p) ↔ i ∈ Set.range primary := by
  rw [← saturated]
  constructor
  · intro e
    obtain ⟨p,hp,nz⟩ := nonzero_wave i
    have v : (energy i:ℝ) - charge i = 0 := by
      apply phase_faithful
      intro s
      apply mul_right_cancel₀ nz
      rw [← co_rotation,e p hp,show phase 0 s = 1 by simp [phase],one_mul]
    exact_mod_cast (sub_eq_zero.mp v).symm
  · intro e p _ s
    rw [co_rotation,e,Int.cast_natCast,sub_self]
    simp [phase]

end
end Theory.KaluzaKlein
