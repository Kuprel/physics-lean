import math.EventFeedbackPredict
import physics.EventFeedbackSeparate

/-!
# Three events fix the launch rates and predict later readings

Under a natural response in a homogeneous space of curvature `k`, the launch rates of the
expansion are fixed by the three constants: `H₀² = (κ(A+B) + Λ)/3 - k` and
`K₀ = k - κ(3A+4B)/6`. Since proper time at three events fixes the constants, it also fixes
the launch rates, which earlier needed readings at the launch itself.

In the example, the six readings at three events single out the flat calibrated history. A
light return of `247/625` at a fourth event on the second half cycle of the light clock then
fixes the matter return there: `529/625`. Seven readings predict the eighth.
-/

namespace Theory.EventGeometry.Feedback

open Real Set

open Lovelock

/-! ## The example -/

/-- On its second half cycle the probe's light return is `247/625` only at light time `4π/3`. -/
theorem probe_seventh {C : History} {f g : ℝ → Spin} {v : ℝ} (r : probe.Motion C f g)
    (u : v ∈ C.D) (q₀ : π ≤ C.η v) (q₁ : C.η v ≤ 2*π)
    (V : probe.light.transition (g v) = 247/625) : C.η v = 4*π/3 := by
  have π₀ := pi_pos
  have ret : probe.light.transition (g v) = 1 - 2*(7/25)*(1-7/25)*(1 - cos (1*C.η v)) := by
    rw [(r.probabilities u).2,probe_values.2.1,probe_values.2.2.2,fringe]
  rw [ret,one_mul] at V
  have c : cos (2*π - C.η v) = cos (2*π/3) := by
    rw [cos_two_pi_sub,show 2*π/3 = π - π/3 by ring,cos_pi_sub,cos_pi_div_three]
    linarith
  have q := injOn_cos ⟨by linarith,by linarith⟩ ⟨by positivity,by linarith⟩ c
  linarith

/-- The calibrated cubic of the example at light times `π` and `4π/3`. -/
theorem probe_clock_late : probe.source.time (5/π) π = 5*π ∧
    probe.source.time (5/π) (4*π/3) = 28*π/3 := by
  refine ⟨?_,?_⟩
  · rw [Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  · rw [Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring

/-- The flat calibrated history of the example, in the standard time label: its proper time is
the calibrated cubic at every light time. -/
theorem probe_reference_cubic : ∃ T₀ : Natural, T₀.Represents 0 strength ∧ ∃ C₀ f₀ g₀,
    probe.Curved 0 T₀ C₀ f₀ g₀ ∧ (∀ x, 0 ≤ x → x ∈ C₀.D) ∧ (∀ x, C₀.η x = x) ∧
      ∀ x, C₀.τ x = probe.source.time (5/π) x := by
  obtain ⟨T₀,v⟩ := exists_calibrated strength_pos
  obtain ⟨f₀,g₀,r₀⟩ := probe.realization strength_pos v Gauge.standard
  refine ⟨T₀,(T₀.represents_iff 0 strength).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩,_,f₀,g₀,
    r₀.curved,fun x hx => mem_Ici.mpr hx,fun _ => rfl,fun x => ?_⟩
  show (probe.world strength_pos).proper x = _
  rw [probe.world_time strength_pos,probe_h]

/-- The readings of `probe_certifies` at three events, with the fourth and sixth returns at
their flat values, force the proper times of the flat calibrated history at all three events,
and that history then gives the proper time at every positive light time. -/
theorem probe_three {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (F : probe.matter.transition (f t) = 601/625)
    (O : probe.light.transition (g w) = 121/625)
    (S : probe.matter.transition (f w) = (577 + 24*√2)/625) :
    κ = strength ∧ Λ = 0 ∧ k = 0 ∧
      ∀ v, v ∈ C.D → 0 < C.η v → C.τ v = probe.source.time (5/π) (C.η v) := by
  have π₀ := pi_pos
  obtain ⟨ηs,τs,ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  have τw : C.τ w = 5*π := (probe_sixth r.toMotion uw p₀ p₁).mp S
  have O₂ := probe_order r.toMotion u n₀ n₁
  have τt : C.τ t = 20*π/9 := by
    rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
    · exact absurd F (O₂.2 h).ne
    · exact h
    · exact absurd F (O₂.1 h).ne'
  obtain ⟨T₀,e₀,C₀,f₀,g₀,r₀,D₀,η₀,τ₀⟩ := probe_reference_cubic
  have d₁ : π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₂ : 2*π/3 ∈ C₀.D := D₀ _ (by positivity)
  have d₃ : π ∈ C₀.D := D₀ _ π₀.le
  obtain ⟨κe,Λe,ke,A⟩ := r.three_events r₀ e e₀ us d₁ u d₂ uw d₃ l₀
    (by rw [ηs,ηt]; linarith) (by rw [ηt,ηw]; linarith)
    (by rw [ηs,η₀]) (by rw [ηt,η₀]) (by rw [ηw,η₀])
    (by rw [τs,τ₀,probe_clock.1]) (by rw [τt,τ₀,probe_clock.2.1])
    (by rw [τw,τ₀,probe_clock_late.1])
  refine ⟨κe,Λe,ke,fun v uv v₀ => ?_⟩
  rw [A v (C.η v) uv (D₀ _ v₀.le) v₀ (η₀ _).symm,τ₀]

/-- In the example, the readings of `probe_three` force the launch rates of the flat calibrated
history, `H₀ = 5/π` and `K₀ = -41/π^2`, under any natural response in a space of any
curvature. -/
theorem probe_launch_rates {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (F : probe.matter.transition (f t) = 601/625)
    (O : probe.light.transition (g w) = 121/625)
    (S : probe.matter.transition (f w) = (577 + 24*√2)/625) :
    C.H 0 = 5/π ∧ C.K 0 = -41/π^2 := by
  obtain ⟨κe,Λe,ke,-⟩ := probe_three e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ p₀ p₁ L M N F O S
  subst κe Λe ke
  obtain ⟨h,c⟩ := r.launch e
  rw [probe_source.1,probe_source.2,strength] at h c
  have p := C.expanding 0 C.launch
  constructor
  · have q : C.H 0^2 = (5/π)^2 := by
      rw [h]
      ring
    exact (pow_left_inj₀ p.le (by positivity) two_ne_zero).mp q
  · rw [c]
    ring

/-- In the example, take any natural response in a homogeneous space of any curvature. Let the
probe show light `499/625` and matter `577/625` at a first event, light `247/625` and matter
`601/625` at a second, light `121/625` and matter `(577+24√2)/625` at a third, and light
`247/625` at a fourth on the second half cycle of the light clock, with the other phases on the
stated half cycles. Then the matter return at the fourth event is `529/625`. -/
theorem probe_eighth {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w v : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π) (p₀ : 4*π ≤ C.τ w) (p₁ : C.τ w ≤ 16*π/3)
    (uv : v ∈ C.D) (q₀ : π ≤ C.η v) (q₁ : C.η v ≤ 2*π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (F : probe.matter.transition (f t) = 601/625)
    (O : probe.light.transition (g w) = 121/625)
    (S : probe.matter.transition (f w) = (577 + 24*√2)/625)
    (V : probe.light.transition (g v) = 247/625) :
    probe.matter.transition (f v) = 529/625 := by
  obtain ⟨-,-,-,A⟩ := probe_three e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ p₀ p₁ L M N F O S
  have ηv := probe_seventh r.toMotion uv q₀ q₁ V
  have τv : C.τ v = 28*π/3 := by
    rw [A v uv (by rw [ηv]; positivity),ηv,probe_clock_late.2]
  have m₃ : probe.m = 3/4 := rfl
  rw [(r.toMotion.probabilities uv).1,probe_values.1,m₃,fringe,τv,
    (show 3/4*(28*π/3) = ((7:ℕ):ℝ)*π by push_cast; ring),cos_nat_mul_pi]
  norm_num

end Theory.EventGeometry.Feedback
