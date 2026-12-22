import math.EventFeedbackLaunch
import physics.EventFeedbackReadout

/-!
# The response constants read at the launch

The classification of natural local responses in four dimensions leaves
two constants: a vacuum term `Λ` and a coupling `κ`. Under any such
response, every coupled history fixes both through its launch values.
These are the expansion rate `H` and its proper time derivative `K`:
`κ = -6K/(3A+4B)` and `Λ = 3H^2 - κ(A+B)`. The response attracts exactly
when the expansion rate is falling at the launch.

The combination `H^2 (3A+4B) + 2K(A+B)` equals `Λ(3A+4B)/3`. The
calibrated Einstein law holds exactly when it vanishes. Against light
time, proper time has slope `1`, then `H` and `2H^2+K` at the launch, and
the two clocks read both times. The calibration hypothesis of the readout
module thus becomes a test on the readings. When the test passes, every
forecast there follows for any natural response.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

variable {T : Natural} {Λ κ : ℝ}

/-! ## The example -/

/-- Under any natural response, the probe forecast `601/625` follows once the
launch values pass the calibration test `82 H^2 + 50 K = 0`. The coupling is
not supplied. -/
theorem probe_launch {T : Natural} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (r : probe.Coupled T C f g) (h : 82*C.H 0^2 + 50*C.K 0 = 0)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    probe.matter.transition (f t) = 601/625 := by
  obtain ⟨κ,k,v⟩ := r.calibrated_iff.mpr (by rw [probe_source.1,probe_source.2]; linarith)
  exact (probe_predicts k v r us l₀ l₁ m₁ u b₀ b₁ L M N).1

end
end Theory.EventGeometry.Feedback
