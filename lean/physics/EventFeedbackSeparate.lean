import math.EventFeedbackSeparate
import physics.EventFeedbackIdentify

/-!
# Three events separate the vacuum term from curvature

In a homogeneous space of curvature `k`, under any natural response with constants `Λ` and
`κ`, the squared rate of the size against light time is

  `(a^2 H)^2 = (κ(Aa+B) + Λa^4)/3 - ka^2`,

a fixed function of the size. One return orders only a combination of `Λ` and `k`. This file
shows that proper times at three light times fix all three constants.

Take two such histories, sourced by the same clocks, that agree in proper time at three
positive light times. The gap between their proper times then vanishes four times, counting
the start, so their sizes agree at three light times. At each of those sizes, the light times
at which the two histories reach it agree. With the start, the gap between those light times
vanishes four times, so its rate vanishes at three sizes beyond one. There the squared rates
agree. Their difference has the form `α(Aa+B) + βa^2 + γa^4`, and such a combination with
three positive zeros is zero. The constants then agree, and the two histories give the same
proper time at every light time.

So readings at three events fix the coupling, the vacuum term and the curvature, and they
predict the matter return at any fourth event from its light return. In flat space two
events suffice.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The example -/

/-- On its first half cycle the probe's light return is `121/625` only at light time `π`. -/
theorem probe_third {C : History} {f g : ℝ → Spin} {w : ℝ} (r : probe.Motion C f g)
    (u : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (O : probe.light.transition (g w) = 121/625) : C.η w = π := by
  have π₀ := pi_pos
  have ret : probe.light.transition (g w) = 1 - 2*(7/25)*(1-7/25)*(1 - cos (1*C.η w)) := by
    rw [(r.probabilities u).2,probe_values.2.1,probe_values.2.2.2,fringe]
  rw [ret,one_mul] at O
  have c : cos (C.η w) = cos π := by
    rw [cos_pi]
    linarith
  exact injOn_cos ⟨c₀,c₁⟩ ⟨π₀.le,le_rfl⟩ c

/-- With the matter phase on its half cycle from `3π` to `4π`, the probe's matter return is
`(577+24√2)/625` exactly at proper time `5π`. -/
theorem probe_sixth {C : History} {f g : ℝ → Spin} {w : ℝ} (r : probe.Motion C f g)
    (u : w ∈ C.D) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3) :
    probe.matter.transition (f w) = (577 + 24*√2)/625 ↔ C.τ w = 5*π := by
  have π₀ := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have ret : probe.matter.transition (f w) = 1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C.τ w)) := by
    rw [(r.probabilities u).1,probe_values.1,m₃,fringe]
  have per : cos (3/4*C.τ w) = cos (4*π - 3/4*C.τ w) := by
    rw [show 4*π - 3/4*C.τ w = 2*π - (3/4*C.τ w - 2*π) by ring,cos_two_pi_sub,cos_sub_two_pi]
  rw [ret,per]
  constructor
  · intro h
    have c : cos (4*π - 3/4*C.τ w) = cos (π/4) := by
      rw [cos_pi_div_four]
      linarith
    have q := injOn_cos ⟨by linarith,by linarith⟩ ⟨by positivity,by linarith⟩ c
    linarith
  · intro h
    rw [h,show 4*π - 3/4*(5*π) = π/4 by ring,cos_pi_div_four]
    ring

/-- On the same half cycle, the probe's matter return rises with proper time through
`(577+24√2)/625` at `5π`. -/
theorem probe_sixth_order {C : History} {f g : ℝ → Spin} {w : ℝ} (r : probe.Motion C f g)
    (u : w ∈ C.D) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3) :
    (5*π < C.τ w → (577 + 24*√2)/625 < probe.matter.transition (f w)) ∧
      (C.τ w < 5*π → probe.matter.transition (f w) < (577 + 24*√2)/625) := by
  have π₀ := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have ret : probe.matter.transition (f w) =
      1 - 2*(24/25)*(1-24/25)*(1 - cos (4*π - 3/4*C.τ w)) := by
    rw [(r.probabilities u).1,probe_values.1,m₃,fringe,
      show 4*π - 3/4*C.τ w = 2*π - (3/4*C.τ w - 2*π) by ring,cos_two_pi_sub,cos_sub_two_pi]
  rw [ret]
  constructor
  · intro a
    have c : cos (π/4) < cos (4*π - 3/4*C.τ w) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by positivity,by linarith⟩ (by linarith)
    rw [cos_pi_div_four] at c
    linarith
  · intro a
    have c : cos (4*π - 3/4*C.τ w) < cos (π/4) :=
      strictAntiOn_cos ⟨by positivity,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_four] at c
    linarith

/-- The flat calibrated history of the example, in the standard time label, with its proper
times at light times `π/3`, `2π/3` and `π`. -/
theorem probe_reference : ∃ T₀ : Natural, T₀.Represents 0 strength ∧ ∃ C₀ f₀ g₀,
    probe.Curved 0 T₀ C₀ f₀ g₀ ∧ (∀ x, 0 ≤ x → x ∈ C₀.D) ∧ (∀ x, C₀.η x = x) ∧
      C₀.τ (π/3) = 2*π/3 ∧ C₀.τ (2*π/3) = 20*π/9 ∧ C₀.τ π = 5*π := by
  obtain ⟨T₀,v⟩ := exists_calibrated strength_pos
  obtain ⟨f₀,g₀,r₀⟩ := probe.realization strength_pos v Gauge.standard
  have tm : ∀ x, (Gauge.standard.curve (probe.world strength_pos)).τ x =
      probe.source.time (5/π) x := by
    intro x
    show (probe.world strength_pos).proper x = _
    rw [probe.world_time strength_pos,probe_h]
  refine ⟨T₀,(T₀.represents_iff 0 strength).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩,_,f₀,g₀,
    r₀.curved,fun x hx => mem_Ici.mpr hx,fun _ => rfl,?_,?_,?_⟩
  · rw [tm]
    exact probe_clock.1
  · rw [tm]
    exact probe_clock.2.1
  · rw [tm,Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring

/-- In the example, take any natural response in a homogeneous space of any curvature `k`.
Let the probe show light `499/625` and matter `577/625` at a first event, light `247/625` at a
second and light `121/625` at a third, with each phase on the stated half cycle. The matter
returns are `601/625` at the second event and `(577+24√2)/625` at the third exactly when the
vacuum term and the curvature both vanish. If the first of these holds and the second fails,
the vacuum term and the curvature are nonzero and have the same sign. -/
theorem probe_certifies {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625) :
    (probe.matter.transition (f t) = 601/625 ∧
        probe.matter.transition (f w) = (577 + 24*√2)/625 ↔ Λ = 0 ∧ k = 0) ∧
      (probe.matter.transition (f t) = 601/625 →
        probe.matter.transition (f w) ≠ (577 + 24*√2)/625 →
          (0 < Λ ∧ 0 < k) ∨ (Λ < 0 ∧ k < 0)) := by
  have π₀ := pi_pos
  obtain ⟨ηs,τs,ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  obtain ⟨T₀,e₀,C₀,f₀,g₀,r₀,D₀,η₀,τ₁,τ₂,τ₃⟩ := probe_reference
  have d₁ : π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₂ : 2*π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₃ : π ∈ C₀.D := D₀ _ π₀.le
  have O₂ := probe_order r.toMotion u n₀ n₁
  have late := probe_sixth r.toMotion uw p₀ p₁
  have forward : probe.matter.transition (f t) = 601/625 →
      probe.matter.transition (f w) = (577 + 24*√2)/625 → Λ = 0 ∧ k = 0 := by
    intro h₂ h₃
    have τt : C.τ t = 20*π/9 := by
      rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
      · exact absurd h₂ (O₂.2 h).ne
      · exact h
      · exact absurd h₂ (O₂.1 h).ne'
    have τw : C.τ w = 5*π := late.mp h₃
    obtain ⟨-,Λe,ke,-⟩ := r.three_events r₀ e e₀ us d₁ u d₂ uw d₃ l₀
      (by rw [ηs,ηt]; linarith) (by rw [ηt,ηw]; linarith)
      (by rw [ηs,η₀]) (by rw [ηt,η₀]) (by rw [ηw,η₀])
      (by rw [τs,τ₁]) (by rw [τt,τ₂]) (by rw [τw,τ₃])
    exact ⟨Λe,ke⟩
  have backward : Λ = 0 → k = 0 → probe.matter.transition (f t) = 601/625 ∧
      probe.matter.transition (f w) = (577 + 24*√2)/625 := by
    intro Λ0 k0
    subst Λ0 k0
    have I := r.flat.identify r₀.flat e e₀ us uw d₁ d₃ l₀ (by rw [ηs,η₀]) (by rw [τs,τ₁])
      (by rw [ηw,η₀]) (by rw [ηs,ηw]; linarith)
    have J := r.flat.identify r₀.flat e e₀ us u d₁ d₂ l₀ (by rw [ηs,η₀]) (by rw [τs,τ₁])
      (by rw [ηt,η₀]) (by rw [ηs,ηt]; linarith)
    have τw : C.τ w = 5*π := (I.2.2 rfl).trans τ₃
    have τt : C.τ t = 20*π/9 := (J.2.2 rfl).trans τ₂
    refine ⟨?_,late.mpr τw⟩
    rw [(r.toMotion.probabilities u).1,τt]
    exact probe_returns.2.2.2
  refine ⟨⟨fun h => forward h.1 h.2,fun h => backward h.1 h.2⟩,fun h₂ h₃ => ?_⟩
  obtain ⟨P₁,P₂,-⟩ := probe_curvature e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N
  rcases lt_trichotomy Λ 0 with hΛ | hΛ | hΛ
  · refine Or.inr ⟨hΛ,?_⟩
    by_contra hk
    exact absurd h₂ (P₂ hΛ.le (not_lt.mp hk) (Or.inl hΛ)).ne
  · exfalso
    rcases lt_trichotomy k 0 with hk | hk | hk
    · exact absurd h₂ (P₁ hΛ.ge hk.le (Or.inr hk)).ne'
    · exact h₃ (backward hΛ hk).2
    · exact absurd h₂ (P₂ hΛ.le hk.le (Or.inr hk)).ne
  · refine Or.inl ⟨hΛ,?_⟩
    by_contra hk
    exact absurd h₂ (P₁ hΛ.le (not_lt.mp hk) (Or.inl hΛ)).ne'

/-- In the example, with the readings of `probe_certifies` and the fourth return at its flat
value `601/625`, the sixth return lies above or below `(577+24√2)/625` exactly as the vacuum term
is positive or negative, and the curvature has the sign of the vacuum term. -/
theorem probe_orders {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (F : probe.matter.transition (f t) = 601/625) :
    ((577 + 24*√2)/625 < probe.matter.transition (f w) ↔ 0 < Λ) ∧
      (probe.matter.transition (f w) < (577 + 24*√2)/625 ↔ Λ < 0) ∧
      (0 < Λ ↔ 0 < k) ∧ (Λ < 0 ↔ k < 0) := by
  have π₀ := pi_pos
  obtain ⟨cert,dich⟩ := probe_certifies e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ p₀ p₁ L M N O
  have signs : (Λ = 0 ∧ k = 0) ∨ (0 < Λ ∧ 0 < k) ∨ (Λ < 0 ∧ k < 0) := by
    by_cases h : probe.matter.transition (f w) = (577 + 24*√2)/625
    · exact Or.inl (cert.mp ⟨F,h⟩)
    · exact Or.inr (dich F h)
  obtain ⟨ηs,τs,ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  obtain ⟨T₀,e₀,C₀,f₀,g₀,r₀,D₀,η₀,τ₁,τ₂,τ₃⟩ := probe_reference
  have d₁ : π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₂ : 2*π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₃ : π ∈ C₀.D := D₀ _ π₀.le
  have O₂ := probe_order r.toMotion u n₀ n₁
  have τt : C.τ t = 20*π/9 := by
    rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
    · exact absurd F (O₂.2 h).ne
    · exact h
    · exact absurd F (O₂.1 h).ne'
  have up : 0 < Λ → 5*π < C.τ w := fun h => by
    have q := (r₀.two_events r e₀ e d₁ us d₂ u d₃ uw (by rw [η₀]; positivity)
      (by rw [η₀,η₀]; linarith) (by rw [η₀,η₀]; linarith) (by rw [η₀,ηs]) (by rw [η₀,ηt])
      (by rw [η₀,ηw]) (by rw [τ₁,τs]) (by rw [τ₂,τt])).1 h
    rwa [τ₃] at q
  have down : Λ < 0 → C.τ w < 5*π := fun h => by
    have q := (r.two_events r₀ e e₀ us d₁ u d₂ uw d₃ l₀ (by rw [ηs,ηt]; linarith)
      (by rw [ηt,ηw]; linarith) (by rw [ηs,η₀]) (by rw [ηt,η₀]) (by rw [ηw,η₀])
      (by rw [τs,τ₁]) (by rw [τt,τ₂])).1 h
    rwa [τ₃] at q
  have so := probe_sixth_order r.toMotion uw p₀ p₁
  have kk : (0 < Λ ↔ 0 < k) ∧ (Λ < 0 ↔ k < 0) := by
    rcases signs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      exact ⟨⟨fun h => by linarith,fun h => by linarith⟩,
        ⟨fun h => by linarith,fun h => by linarith⟩⟩
  refine ⟨⟨fun h => ?_,fun h => so.1 (up h)⟩,⟨fun h => ?_,fun h => so.2 (down h)⟩,kk⟩
  · rcases signs with ⟨Λ0,k0⟩ | ⟨hΛ,-⟩ | ⟨hΛ,-⟩
    · exact absurd (cert.mpr ⟨Λ0,k0⟩).2 h.ne'
    · exact hΛ
    · exact absurd h (not_lt.mpr (so.2 (down hΛ)).le)
  · rcases signs with ⟨Λ0,k0⟩ | ⟨hΛ,-⟩ | ⟨hΛ,-⟩
    · exact absurd (cert.mpr ⟨Λ0,k0⟩).2 h.ne
    · exact absurd h (not_lt.mpr (so.1 (up hΛ)).le)
    · exact hΛ

end
end Theory.EventGeometry.Feedback
