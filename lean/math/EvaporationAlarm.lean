import math.EvaporationApparatus
import math.EvaporationInterference

/-!
# A positive margin for a fixed local detector

A surviving remnant has a local witness. The threshold is twice the
error tolerance so the ideal projection still has positive amplitude
after accounting for the full measurement error.
-/

namespace Theory.EvaporationApparatus
open Filter EvaporationInput EvaporationCollapse EvaporationField
open EvaporationOrder EvaporationDynamics EvaporationInterference
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

def Alarm (S : Setup H K J) (ψ : H) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ a, Approximates S ε a ∧
    ∀ᶠ z in Procedure.cutoffFirst.tail, 2 * ε ≤ ‖a.operator S.O z.1 (S.D.history z.1 z.2 ψ)‖

theorem alarm_iff (h : S.Calibrated) (hl : Local S) {ψ : H} (hu : ‖ψ‖ = 1) :
    Alarm S ψ ↔ Persistent Procedure.cutoffFirst.tail (fun z => (S.D.emission z).remnant ψ) := by
  let p (z : Sample) := ‖S.inventory.localized z.1 (S.D.history z.1 z.2 ψ)‖
  have hp (z) : (S.D.emission z).remnant ψ = p z ^ 2 :=
    (h.local_probability z.1 z.2 ψ).symm
  constructor
  · rintro ⟨ε,hε,a,ha,high⟩
    refine ⟨ε^2,pow_pos hε _,?_⟩
    filter_upwards [reading_error ha hu,high] with z err large
    rw [hp]
    apply pow_le_pow_left₀ hε.le
    dsimp only [p]
    linarith [(abs_le.mp err).2]
  · rintro ⟨δ,hδ,late⟩
    have pos : 0 < Real.sqrt δ / 3 := by positivity
    obtain ⟨a,ha⟩ := hl _ pos
    refine ⟨_,pos,a,ha,?_⟩
    filter_upwards [reading_error ha hu,late] with z err large
    rw [hp] at large
    have lo : Real.sqrt δ ≤ p z :=
      (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,large⟩
    dsimp only [p] at lo
    linarith [(abs_le.mp err).1]

end
end Theory.EvaporationApparatus
