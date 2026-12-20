import math.EventFeedbackRecord
import math.EventFeedbackTolerance
import math.EventFeedbackVacuum

/-!
# The sign of the vacuum term at finite precision

`probe_vacuum` reads the sign of the vacuum term from exact readings: the
fourth return lies above, at or below `601/625` as `Λ` is positive, zero or
negative. Real readings carry errors. This file combines `Coupled.vacuum`,
which compares proper time with the calibrated cubic fitted at any first
event, with the windows of `EventFeedbackTolerance`. Under any natural
response in flat space, with the first three readings known to within
`1/1000`, a fourth return above `608/625` shows `Λ > 0` and one below
`594/625` shows `Λ < 0`. No bound on `Λ` is assumed. The records of
`EventFeedbackRecord` can replace the half-cycle conditions. In a curved
space `Curved.departure` gives the same test: a fourth return above
`608/625` shows `Λ > 0` or `k < 0`, and under the calibrated response it
shows an open space.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- On the half cycle from `π` to `2π` the matter return of the probe rises
with the phase. -/
theorem fringe_rises {z₁ z₂ : ℝ} (a₀ : π ≤ z₁) (b₁ : z₂ ≤ 2*π) (h : z₁ < z₂) :
    fringe (24/25) z₁ < fringe (24/25) z₂ := by
  have c : cos (2*π - z₁) < cos (2*π - z₂) :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [cos_two_pi_sub, cos_two_pi_sub] at c
  unfold fringe
  linarith

/-- The calibrated cubic fitted at a first event read to within `1/1000`.
With the half cycles of `probe_vacuum` at both events and first three
returns within `1/1000` of `499/625`, `577/625` and `247/625`, some positive
rate `h` fits the calibrated cubic to the first event. At the second event
that cubic gives a matter phase between `π` and `2π` and a matter return
within `7/625` of `601/625`. -/
theorem probe_fit {C : History} {f g : ℝ → Spin} {s t : ℝ} (r : probe.Motion C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    ∃ h, 0 < h ∧ C.τ s = probe.source.time h (C.η s) ∧ C.η s < C.η t ∧
      π ≤ 3/4*probe.source.time h (C.η t) ∧ 3/4*probe.source.time h (C.η t) ≤ 2*π ∧
      |fringe (24/25) (3/4*probe.source.time h (C.η t)) - 601/625| ≤ 7/625 := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  rw [(r.probabilities us).2, probe_values.2.1, ν₁, one_mul] at L
  rw [(r.probabilities us).1, probe_values.1, m₃] at M
  rw [(r.probabilities u).2, probe_values.2.1, ν₁, one_mul] at N
  obtain ⟨⟨xs₀, xs₁⟩, ⟨zs₀, zs₁⟩, ⟨xt₀, xt₁⟩⟩ :=
    probe_phases l₀.le l₁ (by linarith) (by linarith) b₀ b₁ L M N
  have st : C.η s < C.η t := by linarith
  obtain ⟨h, hh, fit⟩ : ∃ h ∈ Icc (0:ℝ) 10, probe.source.time h (C.η s) = C.τ s := by
    have c : Continuous fun h => probe.source.time h (C.η s) := by
      unfold Fluid.time
      fun_prop
    have lower : probe.source.time 0 (C.η s) ≤ C.τ s := by
      rw [Fluid.time]
      norm_num
      linarith
    have upper : C.τ s ≤ probe.source.time 10 (C.η s) := by
      have e₁ : 1 ≤ C.η s := by linarith [pi_gt_d2]
      have q₂ : 1 ≤ C.η s^2 := by nlinarith
      have q₃ : 0 ≤ C.η s^3 := pow_nonneg l₀.le 3
      have p₁ := pi_lt_d2
      rw [Fluid.time, probe_source.1, probe_source.2]
      linarith
    obtain ⟨h, hh, e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 10) c.continuousOn
      (⟨lower, upper⟩ : C.τ s ∈ Icc (probe.source.time 0 (C.η s)) (probe.source.time 10 (C.η s)))
    exact ⟨h, hh, e⟩
  have hpos : 0 < h := by
    rcases hh.1.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0, Fluid.time] at fit
      norm_num at fit
      linarith
    · exact h0
  have es : C.τ s/π = C.η s/π + (h*π)*(C.η s/π)^2/2 + 3*(h*π)^2*(C.η s/π)^3/50 := by
    rw [← fit, Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have et : probe.source.time h (C.η t)/π =
      C.η t/π + (h*π)*(C.η t/π)^2/2 + 3*(h*π)^2*(C.η t/π)^3/50 := by
    rw [Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have hb := rate_window (by positivity)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith) es
  have z₀ : 1997/3000 ≤ C.η t/π := by
    rw [le_div_iff₀ π₀]
    linarith
  have z₁ : C.η t/π ≤ 2003/3000 := by
    rw [div_le_iff₀ π₀]
    linarith
  have ft := phase_forecast hb.1 hb.2 z₀ z₁ et
  have pw : |3/4*probe.source.time h (C.η t) - 5*π/3| ≤ π*(221/5000) := by
    have q := mul_div_cancel₀ (probe.source.time h (C.η t)) π₀.ne'
    rw [show 3/4*probe.source.time h (C.η t) - 5*π/3 =
        π*(3/4*(probe.source.time h (C.η t)/π) - 5/3) by linear_combination (-3/4:ℝ)*q,
      abs_mul, abs_of_pos π₀]
    exact mul_le_mul_of_nonneg_left ft π₀.le
  obtain ⟨p₀, p₁⟩ := abs_le.mp pw
  exact ⟨h, hpos, fit.symm, st, by linarith, by linarith, probe_late pw⟩

/-- The sign of the vacuum term from readings known to within `1/1000`. Under
any natural response in flat space, take the half cycles of `probe_vacuum`
and first three returns within `1/1000` of `499/625`, `577/625` and
`247/625`. A fourth return above `608/625` gives `Λ > 0`, and one below
`594/625` gives `Λ < 0`. -/
theorem probe_margin {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    (608/625 < probe.matter.transition (f t) → 0 < Λ) ∧
      (probe.matter.transition (f t) < 594/625 → Λ < 0) := by
  have m₃ : probe.m = 3/4 := rfl
  obtain ⟨h, hpos, fit, st, w₀, w₁, d⟩ := probe_fit r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  obtain ⟨d₀, d₁⟩ := abs_le.mp d
  -- Proper time is ahead of the cubic, on it or behind it as `Λ` is positive,
  -- zero or negative.
  have V := r.vacuum e hpos.le us u l₀ st fit
  have zero : Λ = 0 → C.τ t = probe.source.time h (C.η t) := by
    intro z
    have rp := (T.represents_iff Λ κ).mp e
    have κ₀ : κ ≠ 0 := left_ne_zero_of_mul_eq_one rp.1
    have v : Calibrated T κ := ⟨(mul_eq_zero.mp (rp.2.trans z)).resolve_left κ₀, rp.1⟩
    have l := (r.launch_law e).1
    have A₀ := probe.source.dust
    have B₀ := probe.source.radiation
    have H₀ := C.expanding 0 C.launch
    have q : 0 < κ*(probe.source.A+probe.source.B) := by
      have : 0 < 3*C.H 0^2 := by positivity
      rw [z] at l
      linarith
    have k : 0 < κ := pos_of_mul_pos_left q (by positivity)
    have F := r.field k v
    have es' : C.τ s = probe.source.time (probe.world k).h (C.η s) := by
      rw [F.1.elapsed us, probe.world_time k]
    have et' : C.τ t = probe.source.time (probe.world k).h (C.η t) := by
      rw [F.1.elapsed u, probe.world_time k]
    have a := probe.source.rate_time hpos l₀
    have b := probe.source.rate_time (probe.world k).h_pos l₀
    rw [← fit] at a
    rw [← es'] at b
    rw [et', ← a.symm.trans b]
  have ret : probe.matter.transition (f t) = fringe (24/25) (3/4*C.τ t) := by
    rw [(r.toMotion.probabilities u).1, probe_values.1, m₃]
  refine ⟨fun hi => ?_, fun lo => ?_⟩
  · by_contra! hΛ
    rw [ret] at hi
    rcases hΛ.lt_or_eq with n | z
    · have c := fringe_rises (by linarith) w₁
        (by linarith [V.2 n] : 3/4*C.τ t < 3/4*probe.source.time h (C.η t))
      linarith
    · rw [zero z] at hi
      linarith
  · by_contra! hΛ
    rw [ret] at lo
    rcases hΛ.lt_or_eq with p | z
    · have c := fringe_rises w₀ (by linarith)
        (by linarith [V.1 p] : 3/4*probe.source.time h (C.η t) < 3/4*C.τ t)
      linarith
    · rw [zero z.symm] at lo
      linarith

/-- The same test in a curved space. Under any natural response in a space
of curvature `k`, take the half cycles and readings of `probe_margin`. A
fourth return above `608/625` gives `Λ > 0` or `k < 0`, and one below
`594/625` gives `Λ < 0` or `k > 0`. -/
theorem probe_curved_margin {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    (608/625 < probe.matter.transition (f t) → 0 < Λ ∨ k < 0) ∧
      (probe.matter.transition (f t) < 594/625 → Λ < 0 ∨ 0 < k) := by
  have m₃ : probe.m = 3/4 := rfl
  obtain ⟨h, hpos, fit, st, w₀, w₁, d⟩ := probe_fit r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  obtain ⟨d₀, d₁⟩ := abs_le.mp d
  have V := r.departure e hpos.le us u l₀ st fit
  have ret : probe.matter.transition (f t) = fringe (24/25) (3/4*C.τ t) := by
    rw [(r.toMotion.probabilities u).1, probe_values.1, m₃]
  refine ⟨fun hi => ?_, fun lo => ?_⟩
  · by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_margin e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).1 hi
      linarith
    · have q := V.2 hΛ hk (by
        by_contra! w
        exact z ⟨le_antisymm hΛ w.1, le_antisymm w.2 hk⟩)
      have c := fringe_rises (by linarith) w₁
        (by linarith : 3/4*C.τ t < 3/4*probe.source.time h (C.η t))
      rw [ret] at hi
      linarith
  · by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_margin e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2 lo
      linarith
    · have q := V.1 hΛ hk (by
        by_contra! w
        exact z ⟨le_antisymm w.1 hΛ, le_antisymm hk w.2⟩)
      have c := fringe_rises w₀ (by linarith)
        (by linarith : 3/4*probe.source.time h (C.η t) < 3/4*C.τ t)
      rw [ret] at lo
      linarith

/-- The sign of the curvature from readings known to within `1/1000`. Under
the calibrated response, with the half cycles and readings of
`probe_margin`, a fourth return above `608/625` shows an open space,
`k < 0`, and one below `594/625` a closed space, `k > 0`. -/
theorem probe_open_margin {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    (608/625 < probe.matter.transition (f t) → k < 0) ∧
      (probe.matter.transition (f t) < 594/625 → 0 < k) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  obtain ⟨a, b⟩ := probe_curved_margin e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N
  exact ⟨fun hi => (a hi).resolve_left (lt_irrefl 0),
    fun lo => (b lo).resolve_left (lt_irrefl 0)⟩

/-- The sign of the vacuum term from readings known to within `1/1000`, with
records in place of half cycles. Under any natural response in flat space,
take events `0 < s < t` and the records of `probe_halves`. With the first
three returns within `1/1000` of `499/625`, `577/625` and `247/625`, a fourth
return above `608/625` gives `Λ > 0`, and one below `594/625` gives
`Λ < 0`. -/
theorem probe_recorded_margin {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (s₀ : 0 < s) (st : s < t) (u : t ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Rs : ∀ y ∈ Ico 0 s, probe.matter.transition (f y) ≠ 529/625)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Rf : ∀ y ∈ Ioo 0 t, probe.matter.transition (f y) ≠ 1)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    (608/625 < probe.matter.transition (f t) → 0 < Λ) ∧
      (probe.matter.transition (f t) < 594/625 → Λ < 0) := by
  obtain ⟨us, l₀, l₁, m₁, b₀, b₁, n₀, n₁⟩ := probe_halves r.toMotion s₀ st u Rl Rs Rt Rf
  exact probe_margin e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N

end
end Theory.EventGeometry.Feedback
