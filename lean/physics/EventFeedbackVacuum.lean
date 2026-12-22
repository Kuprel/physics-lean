import math.EventFeedbackVacuum
import physics.EventFeedbackLaunch

/-!
# The held-out return reads the sign of the vacuum term

Any natural local response has a vacuum term `Λ` and a coupling `κ`.
Once `Λ ≠ 0` the sourced equations have no closed form. Their histories
can still be compared with the calibrated forecast. Fit the calibrated
cubic in light time to proper time at one event, with any nonnegative
initial rate. At every later event proper time then runs ahead of the
cubic when `Λ > 0` and behind it when `Λ < 0`. Neither the coupling nor
the time label is needed.

The proof follows four differences along the history. They compare proper
time, the scale, the rate `a^2 H` and the rate of `a^2 H` with the cubic
and its first three derivatives at the same light time. Each difference
changes at a positive multiple of the next one. The last one is
`κA/6 + 2Λa^3/3` minus a constant, so it increases with the scale when
`Λ > 0`. A sign change then passes down the chain, at most once each, and
the fit at the first event fixes the sign at every later event.

In the example the fourth return exceeds `601/625` exactly when the
vacuum term is positive. It equals `601/625` exactly when the term
vanishes and falls below it exactly when the term is negative.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The example -/

/-- Under any natural response, the fourth return in the example reads the sign
of the vacuum term. The readings and half cycles are those of `probe_predicts`,
and the matter phase at the second event lies in its second half cycle. -/
theorem probe_vacuum {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (0 < Λ ↔ 601/625 < probe.matter.transition (f t)) ∧
    (Λ = 0 ↔ probe.matter.transition (f t) = 601/625) ∧
    (Λ < 0 ↔ probe.matter.transition (f t) < 601/625) := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  have ηs : C.η s = π/3 := by
    have q := probe.reads (x := C.η s) (by rw [ν₁,one_mul]; exact l₀.le)
      (by rw [ν₁,one_mul]; exact l₁)
    rw [← (r.toMotion.probabilities us).2,L,probe_times.1] at q
    exact q.symm
  have τs : C.τ s = 2*π/3 := by
    have q := probe.clocks (x := C.τ s) (by rw [m₃]; positivity) (by rw [m₃]; linarith)
    rw [← (r.toMotion.probabilities us).1,M,probe_times.2.1] at q
    exact q.symm
  have ηt : C.η t = 2*π/3 := by
    have q := probe.reads (x := C.η t) (by rw [ν₁,one_mul]; exact b₀)
      (by rw [ν₁,one_mul]; exact b₁)
    rw [← (r.toMotion.probabilities u).2,N,probe_times.2.2] at q
    exact q.symm
  have ret : probe.matter.transition (f t) = 1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C.τ t)) := by
    rw [(r.toMotion.probabilities u).1,probe_values.1,m₃,fringe]
  have V := r.vacuum e (h := 5/π) (by positivity) us u (by rw [ηs]; positivity)
    (by rw [ηs,ηt]; linarith) (by rw [τs,ηs,probe_clock.1])
  rw [ηt,probe_clock.2.1] at V
  have pos : 0 < Λ → 601/625 < probe.matter.transition (f t) := by
    intro p
    have a := V.1 p
    have c : cos (π/3) < cos (2*π - 3/4*C.τ t) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith
  have neg : Λ < 0 → probe.matter.transition (f t) < 601/625 := by
    intro p
    have a := V.2 p
    have c : cos (2*π - 3/4*C.τ t) < cos (π/3) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith
  have zero : Λ = 0 → probe.matter.transition (f t) = 601/625 := by
    intro z
    have rp := (T.represents_iff Λ κ).mp e
    have κ₀ : κ ≠ 0 := left_ne_zero_of_mul_eq_one rp.1
    have v : Calibrated T κ := ⟨(mul_eq_zero.mp (rp.2.trans z)).resolve_left κ₀,rp.1⟩
    have l := (r.launch_law e).1
    have A₀ := probe.source.dust
    have B₀ := probe.source.radiation
    have H₀ := C.expanding 0 C.launch
    have q : 0 < κ*(probe.source.A+probe.source.B) := by
      have : 0 < 3*C.H 0^2 := by positivity
      rw [z] at l
      linarith
    exact (probe_predicts (pos_of_mul_pos_left q (by positivity)) v r us l₀ l₁ m₁ u b₀ b₁
      L M N).1
  refine ⟨⟨pos,fun p => ?_⟩,⟨zero,fun p => ?_⟩,⟨neg,fun p => ?_⟩⟩
  · rcases lt_trichotomy Λ 0 with c | c | c
    · linarith [neg c]
    · linarith [zero c]
    · exact c
  · rcases lt_trichotomy Λ 0 with c | c | c
    · linarith [neg c]
    · exact c
    · linarith [pos c]
  · rcases lt_trichotomy Λ 0 with c | c | c
    · exact c
    · linarith [zero c]
    · linarith [pos c]

end
end Theory.EventGeometry.Feedback
