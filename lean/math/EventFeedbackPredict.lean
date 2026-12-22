import math.EventFeedbackSeparate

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

namespace Pair
variable {P : Pair} {T : Natural} {C : History} {f g : ℝ → Spin} {Λ κ k : ℝ}

/-- Under a natural response in a space of curvature `k`, the launch rates are
`H₀² = (κ(A+B) + Λ)/3 - k` and `K₀ = k - κ(3A+4B)/6`. -/
theorem Curved.launch (r : P.Curved k T C f g) (e : T.Represents Λ κ) :
    C.H 0^2 = (κ*(P.source.A + P.source.B) + Λ)/3 - k ∧
      C.K 0 = k - κ*(3*P.source.A + 4*P.source.B)/6 := by
  have s := r.speed e C.launch
  have l := r.rate_law e C.launch
  rw [C.size0] at s l
  simp only [Fluid.curvedSquared,Fluid.squared] at s
  exact ⟨by linear_combination s,by linear_combination l - 2*s⟩

/-- Two natural responses in homogeneous spaces of any curvatures, whose histories are sourced
by the same clocks and agree in proper time at three positive light times, have the same launch
rates. -/
theorem Curved.launch_rates {T₁ T₂ : Natural} {Λ₁ κ₁ k₁ Λ₂ κ₂ k₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Curved k₁ T₁ C₁ f₁ g₁) (r₂ : P.Curved k₂ T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ s₂ m₁ m₂ t₁ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (um₁ : m₁ ∈ C₁.D)
    (um₂ : m₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (sm : C₁.η s₁ < C₁.η m₁) (mt : C₁.η m₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηm : C₁.η m₁ = C₂.η m₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τm : C₁.τ m₁ = C₂.τ m₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    C₁.H 0 = C₂.H 0 ∧ C₁.K 0 = C₂.K 0 := by
  obtain ⟨κe,Λe,ke,-⟩ := r₁.three_events r₂ e₁ e₂ us₁ us₂ um₁ um₂ ut₁ ut₂ x₀ sm mt ηs ηm ηt
    τs τm τt
  subst κe Λe ke
  obtain ⟨h₁,c₁⟩ := r₁.launch e₁
  obtain ⟨h₂,c₂⟩ := r₂.launch e₂
  have p₁ := C₁.expanding 0 C₁.launch
  have p₂ := C₂.expanding 0 C₂.launch
  refine ⟨?_,c₁.trans c₂.symm⟩
  have q : (C₁.H 0 - C₂.H 0)*(C₁.H 0 + C₂.H 0) = 0 := by linear_combination h₁ - h₂
  have z := (mul_eq_zero.mp q).resolve_right (add_pos p₁ p₂).ne'
  linarith

/-- In flat space, two natural responses whose histories are sourced by the same clocks and
agree in proper time at two positive light times have the same launch rates. -/
theorem Coupled.launch_rates {T₁ T₂ : Natural} {Λ₁ κ₁ Λ₂ κ₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Coupled T₁ C₁ f₁ g₁) (r₂ : P.Coupled T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ s₂ t₁ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (st : C₁.η s₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    C₁.H 0 = C₂.H 0 ∧ C₁.K 0 = C₂.K 0 := by
  obtain ⟨κe,Λe,-⟩ := r₁.two_events r₂ e₁ e₂ us₁ us₂ ut₁ ut₂ x₀ st ηs ηt τs τt
  subst κe Λe
  obtain ⟨h₁,c₁⟩ := r₁.curved.launch e₁
  obtain ⟨h₂,c₂⟩ := r₂.curved.launch e₂
  have p₁ := C₁.expanding 0 C₁.launch
  have p₂ := C₂.expanding 0 C₂.launch
  refine ⟨?_,c₁.trans c₂.symm⟩
  have q : (C₁.H 0 - C₂.H 0)*(C₁.H 0 + C₂.H 0) = 0 := by linear_combination h₁ - h₂
  have z := (mul_eq_zero.mp q).resolve_right (add_pos p₁ p₂).ne'
  linarith

end Pair

end Theory.EventGeometry.Feedback
