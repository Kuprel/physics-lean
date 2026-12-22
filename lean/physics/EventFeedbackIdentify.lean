import math.EventFeedbackIdentify
import physics.EventFeedbackCurvature

/-!
# Four readings fix both constants of the response

Under any natural local response in flat space, the vacuum comparison
gives the sign of `Λ` from the fourth return. This file shows that the
return orders the vacuum terms themselves. Take two natural responses
whose histories agree in proper time at one light time. At every later
light time, the response with the larger vacuum term has the larger
proper time. Equal vacuum terms force equal couplings, and responses
with equal constants give the same proper time at every light time.

The histories are compared at equal light time. Under the response, the
rate of a history's size against light time is a fixed function of the
size. At each light time, the history ahead in size is the one that
reached that size earlier. The gap between the light times at which the
two histories reach a size changes sign at most once, because the gap
between their squared rates does. The common event then fixes the order
of proper time at every later light time.

In the example the fourth return then determines `Λ`, and `Λ` determines
`κ`, so four readings fix both constants.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

open Lovelock

/-! ## The example -/

/-- The example's readings at two events of a history, each on the half cycle that its
inversion uses, with the matter phase at the second event on its second half cycle. -/
structure ProbeReadings (C : History) (f g : ℝ → Spin) (s t : ℝ) : Prop where
  first : s ∈ C.D
  light₀ : 0 < C.η s
  light₁ : C.η s ≤ π
  matter : C.τ s ≤ 4*π/3
  second : t ∈ C.D
  late₀ : 0 ≤ C.η t
  late₁ : C.η t ≤ π
  phase₀ : 4*π/3 ≤ C.τ t
  phase₁ : C.τ t ≤ 8*π/3
  L : probe.light.transition (g s) = 499/625
  M : probe.matter.transition (f s) = 577/625
  N : probe.light.transition (g t) = 247/625

/-- On its second half cycle the probe's matter return rises with proper time. -/
theorem probe_rises {C₁ C₂ : History} {f₁ g₁ f₂ g₂ : ℝ → Spin} {t₁ t₂ : ℝ}
    (r₁ : probe.Motion C₁ f₁ g₁) (r₂ : probe.Motion C₂ f₂ g₂) (u₁ : t₁ ∈ C₁.D)
    (u₂ : t₂ ∈ C₂.D) (n₁ : 4*π/3 ≤ C₁.τ t₁) (n₂ : C₂.τ t₂ ≤ 8*π/3) (lt : C₁.τ t₁ < C₂.τ t₂) :
    probe.matter.transition (f₁ t₁) < probe.matter.transition (f₂ t₂) := by
  have π₀ := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have ret₁ : probe.matter.transition (f₁ t₁) =
      1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C₁.τ t₁)) := by
    rw [(r₁.probabilities u₁).1,probe_values.1,m₃,fringe]
  have ret₂ : probe.matter.transition (f₂ t₂) =
      1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C₂.τ t₂)) := by
    rw [(r₂.probabilities u₂).1,probe_values.1,m₃,fringe]
  have c : cos (2*π - 3/4*C₁.τ t₁) < cos (2*π - 3/4*C₂.τ t₂) :=
    strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  rw [cos_two_pi_sub,cos_two_pi_sub] at c
  rw [ret₁,ret₂]
  linarith

/-- Under flat space, the four readings of the example fix both constants of any natural
response. Of two responses that reproduce the three given readings, the one with the larger
vacuum term gives the larger fourth return. Equal fourth returns occur exactly for equal vacuum
terms, and equal vacuum terms force equal couplings. -/
theorem probe_identifies {T₁ T₂ : Natural} {Λ₁ κ₁ Λ₂ κ₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} {s₁ t₁ s₂ t₂ : ℝ}
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    (r₁ : probe.Coupled T₁ C₁ f₁ g₁) (r₂ : probe.Coupled T₂ C₂ f₂ g₂)
    (h₁ : ProbeReadings C₁ f₁ g₁ s₁ t₁) (h₂ : ProbeReadings C₂ f₂ g₂ s₂ t₂) :
    (Λ₁ < Λ₂ ↔ probe.matter.transition (f₁ t₁) < probe.matter.transition (f₂ t₂)) ∧
    (Λ₁ = Λ₂ ↔ probe.matter.transition (f₁ t₁) = probe.matter.transition (f₂ t₂)) ∧
    (Λ₁ = Λ₂ → κ₁ = κ₂) := by
  have π₀ := pi_pos
  obtain ⟨a₁,b₁,c₁⟩ := probe_events r₁.toMotion h₁.first h₁.light₀ h₁.light₁ h₁.matter
    h₁.second h₁.late₀ h₁.late₁ h₁.L h₁.M h₁.N
  obtain ⟨a₂,b₂,c₂⟩ := probe_events r₂.toMotion h₂.first h₂.light₀ h₂.light₁ h₂.matter
    h₂.second h₂.late₀ h₂.late₁ h₂.L h₂.M h₂.N
  have I := r₁.identify r₂ e₁ e₂ h₁.first h₁.second h₂.first h₂.second
    (by rw [a₁]; positivity) (by rw [a₁,a₂]) (by rw [b₁,b₂]) (by rw [c₁,c₂])
    (by rw [a₁,c₁]; linarith)
  have J := r₂.identify r₁ e₂ e₁ h₂.first h₂.second h₁.first h₁.second
    (by rw [a₂]; positivity) (by rw [a₁,a₂]) (by rw [b₁,b₂]) (by rw [c₁,c₂])
    (by rw [a₂,c₂]; linarith)
  have up := probe_rises r₁.toMotion r₂.toMotion h₁.second h₂.second h₁.phase₀ h₂.phase₁
  have down := probe_rises r₂.toMotion r₁.toMotion h₂.second h₁.second h₂.phase₀ h₁.phase₁
  have same : C₁.τ t₁ = C₂.τ t₂ →
      probe.matter.transition (f₁ t₁) = probe.matter.transition (f₂ t₂) := fun h => by
    rw [(r₁.toMotion.probabilities h₁.second).1,(r₂.toMotion.probabilities h₂.second).1,h]
  refine ⟨⟨fun l => up (I.1 l),fun lt => ?_⟩,⟨fun l => same (I.2.2 l),fun eq => ?_⟩,I.2.1⟩
  · rcases lt_trichotomy Λ₁ Λ₂ with l | l | l
    · exact l
    · exact absurd (same (I.2.2 l)) lt.ne
    · exact absurd (down (J.1 l)) (not_lt.mpr lt.le)
  · rcases lt_trichotomy Λ₁ Λ₂ with l | l | l
    · exact absurd (up (I.1 l)) eq.not_lt
    · exact l
    · exact absurd (down (J.1 l)) eq.symm.not_lt

end
end Theory.EventGeometry.Feedback
