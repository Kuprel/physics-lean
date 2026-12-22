import math.EventFeedbackCurvature
import physics.EventFeedbackVacuum

/-!
# The held-out return reads the sign of the spatial curvature

A homogeneous isotropic space may be curved. With curvature `k` the
sectional curvature of spatial planes is `H^2 + k/a^2`, while the timelike
one stays `-(K+H^2)`. The second jet with these two parameters has the
Einstein tensor `3(H^2+k/a^2)` and `-2K-3H^2-k/a^2` on the diagonal. Under
any natural response with constants `Λ` and `κ`, the rate of `a^2 H`
against light time becomes `κA/6 + 2Λa^3/3 - ka`.

The comparison with the flat calibrated cubic then runs as for the
vacuum term alone. Fit the cubic to proper time at one event. At every
later event proper time is ahead of it when `Λ ≥ 0` and `k ≤ 0`, not both
zero, and behind it when `Λ ≤ 0` and `k ≥ 0`, not both zero. An open space
acts on the forecast like a positive vacuum term and a closed space like
a negative one.

In the example with the calibrated response, the fourth return exceeds
`601/625` exactly when space is open, equals it exactly when space is flat
and falls below it exactly when space is closed.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

variable {T : Natural} {Λ κ : ℝ}

/-! ## The example -/

/-- The three probe readings on their half cycles give the light and proper
times they encode. -/
theorem probe_events {C : History} {f g : ℝ → Spin} {s t : ℝ} (r : probe.Motion C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    C.η s = π/3 ∧ C.τ s = 2*π/3 ∧ C.η t = 2*π/3 := by
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  refine ⟨?_,?_,?_⟩
  · have q := probe.reads (x := C.η s) (by rw [ν₁,one_mul]; exact l₀.le)
      (by rw [ν₁,one_mul]; exact l₁)
    rw [← (r.probabilities us).2,L,probe_times.1] at q
    exact q.symm
  · have q := probe.clocks (x := C.τ s) (by rw [m₃]; positivity) (by rw [m₃]; linarith)
    rw [← (r.probabilities us).1,M,probe_times.2.1] at q
    exact q.symm
  · have q := probe.reads (x := C.η t) (by rw [ν₁,one_mul]; exact b₀)
      (by rw [ν₁,one_mul]; exact b₁)
    rw [← (r.probabilities u).2,N,probe_times.2.2] at q
    exact q.symm

/-- With the matter phase on its second half cycle, the probe's matter return
lies above or below `601/625` as proper time lies above or below `20π/9`. -/
theorem probe_order {C : History} {f g : ℝ → Spin} {t : ℝ} (r : probe.Motion C f g)
    (u : t ∈ C.D) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3) :
    (20*π/9 < C.τ t → 601/625 < probe.matter.transition (f t)) ∧
    (C.τ t < 20*π/9 → probe.matter.transition (f t) < 601/625) := by
  have π₀ := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have ret : probe.matter.transition (f t) = 1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C.τ t)) := by
    rw [(r.probabilities u).1,probe_values.1,m₃,fringe]
  constructor
  · intro a
    have c : cos (π/3) < cos (2*π - 3/4*C.τ t) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith
  · intro a
    have c : cos (2*π - 3/4*C.τ t) < cos (π/3) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith

/-- Under any natural response in a space of curvature `k`, the fourth return
in the example lies above `601/625` when `Λ ≥ 0` and `k ≤ 0`, not both zero,
below it when `Λ ≤ 0` and `k ≥ 0`, not both zero, and at it when both vanish. -/
theorem probe_curvature {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (0 ≤ Λ → k ≤ 0 → (0 < Λ ∨ k < 0) → 601/625 < probe.matter.transition (f t)) ∧
    (Λ ≤ 0 → 0 ≤ k → (Λ < 0 ∨ 0 < k) → probe.matter.transition (f t) < 601/625) ∧
    (Λ = 0 → k = 0 → probe.matter.transition (f t) = 601/625) := by
  have π₀ := pi_pos
  obtain ⟨ηs,τs,ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have V := r.departure e (h := 5/π) (by positivity) us u (by rw [ηs]; positivity)
    (by rw [ηs,ηt]; linarith) (by rw [τs,ηs,probe_clock.1])
  rw [ηt,probe_clock.2.1] at V
  have O := probe_order r.toMotion u n₀ n₁
  refine ⟨fun a b c => O.1 (V.1 a b c),fun a b c => O.2 (V.2 a b c),fun a b => ?_⟩
  subst a
  subst b
  exact (probe_vacuum e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1.mp rfl

/-- With the calibrated response, the fourth return in the example reads the
sign of the spatial curvature. -/
theorem probe_open {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (k < 0 ↔ 601/625 < probe.matter.transition (f t)) ∧
    (k = 0 ↔ probe.matter.transition (f t) = 601/625) ∧
    (0 < k ↔ probe.matter.transition (f t) < 601/625) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  have c := probe_curvature e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N
  have neg : k < 0 → 601/625 < probe.matter.transition (f t) := fun p =>
    c.1 le_rfl p.le (Or.inr p)
  have pos : 0 < k → probe.matter.transition (f t) < 601/625 := fun p =>
    c.2.1 le_rfl p.le (Or.inr p)
  have zero : k = 0 → probe.matter.transition (f t) = 601/625 := fun p => c.2.2 rfl p
  refine ⟨⟨neg,fun p => ?_⟩,⟨zero,fun p => ?_⟩,⟨pos,fun p => ?_⟩⟩
  · rcases lt_trichotomy k 0 with q | q | q
    · exact q
    · linarith [zero q]
    · linarith [pos q]
  · rcases lt_trichotomy k 0 with q | q | q
    · linarith [neg q]
    · exact q
    · linarith [pos q]
  · rcases lt_trichotomy k 0 with q | q | q
    · linarith [neg q]
    · linarith [zero q]
    · exact q

end
end Theory.EventGeometry.Feedback
