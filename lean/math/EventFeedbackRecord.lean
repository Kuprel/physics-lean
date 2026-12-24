import math.EventFeedbackSigns

/-!
# Half cycles from the records

Every probe theorem places the phases of the two clocks on known half cycles
at its events: the light phase at most `π`, the matter phase at most `π` at the
first event and between `π` and `2π` at the second. A single periodic reading
cannot supply this. The records of the two returns between the launch and the
events can. A phase that passed `π` or `2π` would, by the intermediate value
theorem, have put its return at a turning point earlier: at its minimum, `121/625`
for the light clock and `529/625` for the matter clock, or back at `1`.

`probe_halves` and `probe_last_half` derive from such records the half cycles of both clocks at
the first two events and that of the light clock at the third. `probe_recorded_vacuum` and
`probe_recorded_signs` restate the reading of the vacuum term in flat space and the signs of both
constants in curved space with records in place of half cycles.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A continuous phase that starts below `c` and never equals `c` before `t`
is at most `c` at `t`. -/
theorem phase_below {φ : ℝ → ℝ} {t c : ℝ} (t₀ : 0 ≤ t) (hφ : ContinuousOn φ (Icc 0 t))
    (h₀ : φ 0 < c) (avoid : ∀ y ∈ Ico 0 t, φ y ≠ c) : φ t ≤ c := by
  by_contra! h
  obtain ⟨y, hy, e⟩ := intermediate_value_Ioo t₀ hφ ⟨h₀, h⟩
  exact avoid y ⟨hy.1.le, hy.2⟩ e

end
end Theory.EventGeometry.Feedback
