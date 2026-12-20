import math.EventFeedbackIdentify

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

/-- A combination `α(Ax+B) + βx^2 + γx^4` with `A, B > 0` that vanishes at three distinct
positive points is zero. -/
theorem gap_roots {A B α β γ r₁ r₂ r₃ : ℝ} (A₀ : 0 < A) (B₀ : 0 < B) (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) (h₃ : r₂ < r₃)
    (e₁ : α*(A*r₁ + B) + β*r₁^2 + γ*r₁^4 = 0) (e₂ : α*(A*r₂ + B) + β*r₂^2 + γ*r₂^4 = 0)
    (e₃ : α*(A*r₃ + B) + β*r₃^2 + γ*r₃^4 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have p₂ : 0 < r₂ := h₁.trans h₂
  have p₃ : 0 < r₃ := p₂.trans h₃
  have D : 0 < (r₂-r₁)*(r₃-r₁)*(r₃-r₂)*
      (B*(r₁+r₂)*(r₁+r₃)*(r₂+r₃) + A*r₁*r₂*r₃*(r₁+r₂+r₃)) := by
    have a : 0 < r₂ - r₁ := by linarith
    have b : 0 < r₃ - r₁ := by linarith
    have c : 0 < r₃ - r₂ := by linarith
    have d : 0 < B*(r₁+r₂)*(r₁+r₃)*(r₂+r₃) + A*r₁*r₂*r₃*(r₁+r₂+r₃) := by positivity
    exact mul_pos (mul_pos (mul_pos a b) c) d
  have k : α*((r₂-r₁)*(r₃-r₁)*(r₃-r₂)*
      (B*(r₁+r₂)*(r₁+r₃)*(r₂+r₃) + A*r₁*r₂*r₃*(r₁+r₂+r₃))) = 0 := by
    linear_combination (r₂^2*r₃^4 - r₃^2*r₂^4)*e₁ - (r₁^2*r₃^4 - r₃^2*r₁^4)*e₂ +
      (r₁^2*r₂^4 - r₂^2*r₁^4)*e₃
  have a : α = 0 := (mul_eq_zero.mp k).resolve_right D.ne'
  subst a
  have G : 0 < r₁^2*r₂^2*(r₂^2 - r₁^2) := by
    have s : r₁^2 < r₂^2 := pow_lt_pow_left₀ h₂ h₁.le (by norm_num)
    have t : 0 < r₂^2 - r₁^2 := by linarith
    exact mul_pos (by positivity) t
  have g : γ*(r₁^2*r₂^2*(r₂^2 - r₁^2)) = 0 := by linear_combination r₁^2*e₂ - r₂^2*e₁
  have c : γ = 0 := (mul_eq_zero.mp g).resolve_right G.ne'
  subst c
  have b : β*r₁^2 = 0 := by linear_combination e₁
  exact ⟨rfl,(mul_eq_zero.mp b).resolve_right (by positivity),rfl⟩

/-- If `α(Ax+B) + βx^2 + γx^4` with `A, B, γ > 0` vanishes at `0 < r₁ < r₂`, it is positive at
every point beyond `r₂`. -/
theorem gap_sign {A B α β γ r₁ r₂ x : ℝ} (A₀ : 0 < A) (B₀ : 0 < B) (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) (e₁ : α*(A*r₁ + B) + β*r₁^2 + γ*r₁^4 = 0)
    (e₂ : α*(A*r₂ + B) + β*r₂^2 + γ*r₂^4 = 0) (g : 0 < γ) (hx : r₂ < x) :
    0 < α*(A*x + B) + β*x^2 + γ*x^4 := by
  by_contra! n
  have x₀ : 0 < x := (h₁.trans h₂).trans hx
  have i : x*x⁻¹ = 1 := mul_inv_cancel₀ x₀.ne'
  have v : γ + β*x⁻¹^2 + α*A*x⁻¹^3 + α*B*x⁻¹^4 ≤ 0 := by
    have q : γ + β*x⁻¹^2 + α*A*x⁻¹^3 + α*B*x⁻¹^4 =
        x⁻¹^4*(α*(A*x + B) + β*x^2 + γ*x^4) := by
      linear_combination (-(γ*(1 + x*x⁻¹ + (x*x⁻¹)^2 + (x*x⁻¹)^3) + β*x⁻¹^2*(1 + x*x⁻¹) +
        α*A*x⁻¹^3))*i
    rw [q]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have c : Continuous fun s : ℝ => γ + β*s^2 + α*A*s^3 + α*B*s^4 := by fun_prop
  obtain ⟨s,hs,ps⟩ := intermediate_value_Icc' (inv_pos.2 x₀).le c.continuousOn
    ⟨v,by simpa using g.le⟩
  have ps' : γ + β*s^2 + α*A*s^3 + α*B*s^4 = 0 := ps
  have s₀ : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e] at ps'
      norm_num at ps'
      linarith
    · exact e
  have j : s*s⁻¹ = 1 := mul_inv_cancel₀ s₀.ne'
  have far : r₂ < s⁻¹ := hx.trans_le ((le_inv_comm₀ s₀ x₀).mp hs.2)
  have e₃ : α*(A*s⁻¹ + B) + β*s⁻¹^2 + γ*s⁻¹^4 = 0 := by
    linear_combination s⁻¹^4*ps' - (α*A*s⁻¹*(1 + s*s⁻¹ + (s*s⁻¹)^2) +
      α*B*(1 + s*s⁻¹ + (s*s⁻¹)^2 + (s*s⁻¹)^3) + β*s⁻¹^2*(1 + s*s⁻¹))*j
  have z := (gap_roots A₀ B₀ h₁ h₂ far e₁ e₂ e₃).2.2
  linarith

/-- A combination `α(Ax+B) + βx^2` with `A, B > 0` that vanishes at two distinct positive points
is zero. -/
theorem gap_pair {A B α β r₁ r₂ : ℝ} (A₀ : 0 < A) (B₀ : 0 < B) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (e₁ : α*(A*r₁ + B) + β*r₁^2 = 0) (e₂ : α*(A*r₂ + B) + β*r₂^2 = 0) : α = 0 ∧ β = 0 := by
  have p₂ : 0 < r₂ := h₁.trans h₂
  have D : 0 < A*r₁*r₂*(r₂ - r₁) + B*(r₂^2 - r₁^2) := by
    have a : 0 < r₂ - r₁ := by linarith
    have b : r₁^2 < r₂^2 := pow_lt_pow_left₀ h₂ h₁.le (by norm_num)
    have c := mul_pos (mul_pos (mul_pos A₀ h₁) p₂) a
    have d := mul_pos B₀ (sub_pos.2 b)
    linarith
  have k : α*(A*r₁*r₂*(r₂ - r₁) + B*(r₂^2 - r₁^2)) = 0 := by
    linear_combination r₂^2*e₁ - r₁^2*e₂
  have a : α = 0 := (mul_eq_zero.mp k).resolve_right D.ne'
  subst a
  have b : β*r₁^2 = 0 := by linear_combination e₁
  exact ⟨rfl,(mul_eq_zero.mp b).resolve_right (by positivity)⟩

namespace History
variable {C₁ C₂ : History} {t₁ t₂ : ℝ}

/-- Two histories that agree in proper time at light times `p < q` before `C₁.η t₁` have
equal sizes at some light time between them. -/
theorem size_meets (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂)
    (ηt : C₁.η t₁ = C₂.η t₂) {p q : ℝ} (p₀ : 0 ≤ p) (pq : p < q) (qX : q ≤ C₁.η t₁)
    (ep : properGap C₁ C₂ t₁ t₂ p = 0) (eq : properGap C₁ C₂ t₁ t₂ q = 0) :
    ∃ c ∈ Ioo p q, sizeGap C₁ C₂ t₁ t₂ c = 0 := by
  obtain ⟨Gc,Gd⟩ := proper_gap ut₁ ut₂ t₁₀ t₂₀ ηt
  exact exists_hasDerivAt_eq_zero pq (Gc.mono (Icc_subset_Icc p₀ qX)) (ep.trans eq.symm)
    (fun y hy => Gd y ⟨p₀.trans_lt hy.1,hy.2.trans_le qX⟩)

/-- Where two histories have equal sizes at a positive light time before `C₁.η t₁`, that size
lies strictly between `1` and both final sizes, and both histories reach it at the same light
time. -/
theorem reach_meets (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂)
    (ηt : C₁.η t₁ = C₂.η t₂) {c : ℝ} (hc : c ∈ Ioo 0 (C₁.η t₁))
    (ec : sizeGap C₁ C₂ t₁ t₂ c = 0) :
    1 < C₁.a (invOn C₁.η 0 t₁ c) ∧ C₁.a (invOn C₁.η 0 t₁ c) < min (C₁.a t₁) (C₂.a t₂) ∧
      reachGap C₁ C₂ t₁ t₂ (C₁.a (invOn C₁.η 0 t₁ c)) = 0 := by
  have hcI : c ∈ Icc 0 (C₁.η t₁) := Ioo_subset_Icc_self hc
  have hcI₂ : c ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hcI
  have eqc : C₂.a (invOn C₂.η 0 t₂ c) = C₁.a (invOn C₁.η 0 t₁ c) := by
    rw [sizeGap] at ec
    linarith
  obtain ⟨-,Bec,-,-⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hcI eqc.le
  obtain ⟨-,Cec⟩ := C₁.size_light_reach ut₁ t₁₀ hcI
  have one : 1 < C₁.a (invOn C₁.η 0 t₁ c) := by
    have k := C₁.size_light_mono ut₁ t₁₀ (left_mem_Icc.2 (hcI.1.trans hcI.2)) hcI hc.1
    simp only [C₁.light_at_zero ut₁ t₁₀,C₁.size0] at k
    exact k
  have top₁ : C₁.a (invOn C₁.η 0 t₁ c) < C₁.a t₁ := by
    have k := C₁.size_light_mono ut₁ t₁₀ hcI (right_mem_Icc.2 (hcI.1.trans hcI.2)) hc.2
    simp only [C₁.light_at ut₁ t₁₀ (right_mem_Icc.2 t₁₀.le)] at k
    exact k
  have top₂ : C₂.a (invOn C₂.η 0 t₂ c) < C₂.a t₂ := by
    have hc₂ : c < C₂.η t₂ := by rw [← ηt]; exact hc.2
    have k := C₂.size_light_mono ut₂ t₂₀ hcI₂ (right_mem_Icc.2 (hcI₂.1.trans hcI₂.2)) hc₂
    simp only [C₂.light_at ut₂ t₂₀ (right_mem_Icc.2 t₂₀.le)] at k
    exact k
  refine ⟨one,lt_min top₁ (by rw [← eqc]; exact top₂),?_⟩
  rw [reachGap,Cec,← eqc,Bec,sub_self]

/-- Between two sizes at which the two histories arrive at the same light times, there is a
size at which their squared rates agree. -/
theorem rate_meets {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂)
    {ρ σ : ℝ} (ρ₁ : 1 ≤ ρ) (ρσ : ρ < σ) (σm : σ ≤ min (C₁.a t₁) (C₂.a t₂))
    (eρ : reachGap C₁ C₂ t₁ t₂ ρ = 0) (eσ : reachGap C₁ C₂ t₁ t₂ σ = 0) :
    ∃ r ∈ Ioo ρ σ, F₁ r = F₂ r := by
  obtain ⟨-,Δc,w,Δd⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  obtain ⟨r,hr,wr⟩ := exists_hasDerivAt_eq_zero ρσ (Δc.mono (Icc_subset_Icc ρ₁ σm))
    (eρ.trans eσ.symm) (fun x hx => (Δd x ⟨ρ₁.trans_lt hx.1,hx.2.trans_le σm⟩).1)
  have k := Δd r ⟨ρ₁.trans_lt hr.1,hr.2.trans_le σm⟩
  have a : 0 ≤ F₂ r - F₁ r := k.2.1.mp wr.ge
  have b : F₂ r - F₁ r ≤ 0 := not_lt.mp fun h => by
    have l := k.2.2.mpr h
    rw [wr] at l
    exact lt_irrefl 0 l
  exact ⟨r,hr,by linarith⟩

/-- Two histories whose squared rates are fixed functions of their sizes, and that agree in
proper time at three positive light times. Their squared rates agree at three sizes beyond
one. -/
theorem three_meets {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    {s₁ s₂ m₁ m₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (um₁ : m₁ ∈ C₁.D) (um₂ : m₂ ∈ C₂.D)
    (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (sm : C₁.η s₁ < C₁.η m₁) (mt : C₁.η m₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηm : C₁.η m₁ = C₂.η m₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τm : C₁.τ m₁ = C₂.τ m₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    ∃ r₁ r₂ r₃, 1 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ F₁ r₁ = F₂ r₁ ∧ F₁ r₂ = F₂ r₂ ∧
      F₁ r₃ = F₂ r₃ := by
  have X := sm.trans mt
  obtain ⟨t₁₀,t₂₀,Gs,c₁,hc₁,ec₁⟩ := meet us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt X
  obtain ⟨-,-,Gm,-⟩ := meet um₁ ut₁ um₂ ut₂ (x₀.trans sm) ηm τm ηt mt
  have Gt : properGap C₁ C₂ t₁ t₂ (C₁.η t₁) = 0 := by
    rw [(proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt).2.1,τt,sub_self]
  obtain ⟨c₂,hc₂,ec₂⟩ := size_meets ut₁ ut₂ t₁₀ t₂₀ ηt x₀.le sm mt.le Gs Gm
  obtain ⟨c₃,hc₃,ec₃⟩ := size_meets ut₁ ut₂ t₁₀ t₂₀ ηt (x₀.trans sm).le mt le_rfl Gm Gt
  obtain ⟨o₁,top₁,z₁⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨hc₁.1,hc₁.2.trans X⟩ ec₁
  obtain ⟨o₂,top₂,z₂⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨x₀.trans hc₂.1,hc₂.2.trans mt⟩ ec₂
  obtain ⟨-,top₃,z₃⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨(x₀.trans sm).trans hc₃.1,hc₃.2⟩ ec₃
  have I₁ : c₁ ∈ Icc 0 (C₁.η t₁) := ⟨hc₁.1.le,(hc₁.2.trans X).le⟩
  have I₂ : c₂ ∈ Icc 0 (C₁.η t₁) := ⟨(x₀.trans hc₂.1).le,(hc₂.2.trans mt).le⟩
  have I₃ : c₃ ∈ Icc 0 (C₁.η t₁) := ⟨((x₀.trans sm).trans hc₃.1).le,hc₃.2.le⟩
  have l₁₂ : C₁.a (invOn C₁.η 0 t₁ c₁) < C₁.a (invOn C₁.η 0 t₁ c₂) :=
    C₁.size_light_mono ut₁ t₁₀ I₁ I₂ (hc₁.2.trans hc₂.1)
  have l₂₃ : C₁.a (invOn C₁.η 0 t₁ c₂) < C₁.a (invOn C₁.η 0 t₁ c₃) :=
    C₁.size_light_mono ut₁ t₁₀ I₂ I₃ (hc₂.2.trans hc₃.1)
  obtain ⟨Δ1,-,-⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  obtain ⟨r₁,hr₁,e₁⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ le_rfl o₁ top₁.le Δ1 z₁
  obtain ⟨r₂,hr₂,e₂⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ o₁.le l₁₂ top₂.le z₁ z₂
  obtain ⟨r₃,hr₃,e₃⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ o₂.le l₂₃ top₃.le z₂ z₃
  exact ⟨r₁,r₂,r₃,hr₁.1,hr₁.2.trans hr₂.1,hr₂.2.trans hr₃.1,e₁,e₂,e₃⟩

/-- Two histories whose squared rates are fixed functions of their sizes, and that agree in
proper time at two positive light times. Their squared rates agree at two sizes beyond one. -/
theorem two_meets {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    {s₁ s₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (st : C₁.η s₁ < C₁.η t₁) (ηs : C₁.η s₁ = C₂.η s₂)
    (ηt : C₁.η t₁ = C₂.η t₂) (τs : C₁.τ s₁ = C₂.τ s₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    ∃ r₁ r₂, 1 < r₁ ∧ r₁ < r₂ ∧ F₁ r₁ = F₂ r₁ ∧ F₁ r₂ = F₂ r₂ := by
  obtain ⟨t₁₀,t₂₀,Gs,c₁,hc₁,ec₁⟩ := meet us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st
  have Gt : properGap C₁ C₂ t₁ t₂ (C₁.η t₁) = 0 := by
    rw [(proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt).2.1,τt,sub_self]
  obtain ⟨c₂,hc₂,ec₂⟩ := size_meets ut₁ ut₂ t₁₀ t₂₀ ηt x₀.le st le_rfl Gs Gt
  obtain ⟨o₁,top₁,z₁⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨hc₁.1,hc₁.2.trans st⟩ ec₁
  obtain ⟨-,top₂,z₂⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨x₀.trans hc₂.1,hc₂.2⟩ ec₂
  have I₁ : c₁ ∈ Icc 0 (C₁.η t₁) := ⟨hc₁.1.le,(hc₁.2.trans st).le⟩
  have I₂ : c₂ ∈ Icc 0 (C₁.η t₁) := ⟨(x₀.trans hc₂.1).le,hc₂.2.le⟩
  have l₁₂ : C₁.a (invOn C₁.η 0 t₁ c₁) < C₁.a (invOn C₁.η 0 t₁ c₂) :=
    C₁.size_light_mono ut₁ t₁₀ I₁ I₂ (hc₁.2.trans hc₂.1)
  obtain ⟨Δ1,-,-⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  obtain ⟨r₁,hr₁,e₁⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ le_rfl o₁ top₁.le Δ1 z₁
  obtain ⟨r₂,hr₂,e₂⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ o₁.le l₁₂ top₂.le z₁ z₂
  exact ⟨r₁,r₂,hr₁.1,hr₁.2.trans hr₂.1,e₁,e₂⟩

/-- Two histories whose squared rates are fixed functions of their sizes, and that agree in
proper time at two positive light times. Suppose that whenever the squared rates agree at two
sizes beyond one, the second is above the first at every larger size. Then the second history
is ahead in proper time at every later light time. -/
theorem overtakes_two {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    (beyond : ∀ r₁ r₂ x, 1 < r₁ → r₁ < r₂ → r₂ < x → F₁ r₁ = F₂ r₁ → F₁ r₂ = F₂ r₂ →
      0 < F₂ x - F₁ x)
    {s₁ s₂ m₁ m₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (um₁ : m₁ ∈ C₁.D) (um₂ : m₂ ∈ C₂.D)
    (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (sm : C₁.η s₁ < C₁.η m₁) (mt : C₁.η m₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηm : C₁.η m₁ = C₂.η m₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τm : C₁.τ m₁ = C₂.τ m₂) : C₁.τ t₁ < C₂.τ t₂ := by
  have X := sm.trans mt
  obtain ⟨t₁₀,t₂₀,Gs,c₁,hc₁,ec₁⟩ := meet us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt X
  obtain ⟨-,-,Gm,-⟩ := meet um₁ ut₁ um₂ ut₂ (x₀.trans sm) ηm τm ηt mt
  obtain ⟨c₂,hc₂,ec₂⟩ := size_meets ut₁ ut₂ t₁₀ t₂₀ ηt x₀.le sm mt.le Gs Gm
  obtain ⟨o₁,top₁,z₁⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨hc₁.1,hc₁.2.trans X⟩ ec₁
  obtain ⟨-,top₂,z₂⟩ := reach_meets ut₁ ut₂ t₁₀ t₂₀ ηt ⟨x₀.trans hc₂.1,hc₂.2.trans mt⟩ ec₂
  have I₁ : c₁ ∈ Icc 0 (C₁.η t₁) := ⟨hc₁.1.le,(hc₁.2.trans X).le⟩
  have I₂ : c₂ ∈ Icc 0 (C₁.η t₁) := ⟨(x₀.trans hc₂.1).le,(hc₂.2.trans mt).le⟩
  have l₁₂ : C₁.a (invOn C₁.η 0 t₁ c₁) < C₁.a (invOn C₁.η 0 t₁ c₂) :=
    C₁.size_light_mono ut₁ t₁₀ I₁ I₂ (hc₁.2.trans hc₂.1)
  obtain ⟨Δ1,Δc,w,Δd⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  obtain ⟨ρ₁,hρ₁,f₁⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ le_rfl o₁ top₁.le Δ1 z₁
  obtain ⟨ρ₂,hρ₂,f₂⟩ := rate_meets v₁ v₂ ut₁ ut₂ t₁₀ t₂₀ o₁.le l₁₂ top₂.le z₁ z₂
  have one : 1 ≤ C₁.a (invOn C₁.η 0 t₁ c₂) := (o₁.trans l₁₂).le
  have P := grows_on (Δc.mono (Icc_subset_Icc one le_rfl))
    (fun x hx => (Δd x ⟨one.trans_lt hx.1,hx.2⟩).1)
    (fun x hx => (Δd x ⟨one.trans_lt hx.1,hx.2⟩).2.2.mpr
      (beyond ρ₁ ρ₂ x hρ₁.1 (hρ₁.2.trans hρ₂.1) (hρ₂.2.trans hx.1) f₁ f₂)) z₂.ge
  have hcI₂ : c₂ ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact I₂
  have eqc : C₂.a (invOn C₂.η 0 t₂ c₂) = C₁.a (invOn C₁.η 0 t₁ c₂) := by
    rw [sizeGap] at ec₂
    linarith
  have pos : ∀ y, c₂ < y → y ≤ C₁.η t₁ → 0 < sizeGap C₁ C₂ t₁ t₂ y := by
    intro y cy yX
    by_contra! n
    have le : C₂.a (invOn C₂.η 0 t₂ y) ≤ C₁.a (invOn C₁.η 0 t₁ y) := by
      rw [sizeGap] at n
      linarith
    have hy : y ∈ Icc 0 (C₁.η t₁) := ⟨I₂.1.trans cy.le,yX⟩
    have hy₂ : y ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hy
    obtain ⟨m,Be,Cle,-⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hy le
    have up : C₂.a (invOn C₂.η 0 t₂ c₂) < C₂.a (invOn C₂.η 0 t₂ y) :=
      C₂.size_light_mono ut₂ t₂₀ hcI₂ hy₂ cy
    have k := P (C₂.a (invOn C₂.η 0 t₂ y)) (eqc.symm.trans_lt up)
      (le_min m.2 (C₂.size_light_reach ut₂ t₂₀ hy₂).1.2)
    rw [reachGap,Be] at k
    linarith
  obtain ⟨Gc,Gd⟩ := proper_gap ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨-,GX,-⟩ := proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨c',hc',ec'⟩ := exists_hasDerivAt_eq_slope (properGap C₁ C₂ t₁ t₂)
    (sizeGap C₁ C₂ t₁ t₂) mt (Gc.mono (Icc_subset_Icc (x₀.trans sm).le le_rfl))
    (fun y hy => Gd y ⟨(x₀.trans sm).trans hy.1,hy.2⟩)
  have k : 0 < (properGap C₁ C₂ t₁ t₂ (C₁.η t₁) - properGap C₁ C₂ t₁ t₂ (C₁.η m₁)) /
      (C₁.η t₁ - C₁.η m₁) := by
    rw [← ec']
    exact pos c' (hc₂.2.trans hc'.1) hc'.2.le
  rw [GX,Gm,lt_div_iff₀ (by linarith),zero_mul] at k
  linarith

end History

namespace Fluid
variable (F : Fluid)

/-- In a space of curvature `k`, under a natural response with constants `Λ` and `κ`, the
squared rate of the size against light time, as a function of the size. -/
def curvedSquared (Λ κ k x : ℝ) : ℝ := F.squared Λ κ x - k*x^2

end Fluid

namespace Pair
variable {P : Pair} {T : Natural} {C : History} {f g : ℝ → Spin} {Λ κ k : ℝ}

/-- Under any natural response in a space of curvature `k`, the squared rate of the size
against light time is `(κ(Aa+B) + Λa^4)/3 - ka^2`. -/
theorem Curved.speed (r : P.Curved k T C f g) (e : T.Represents Λ κ) {y : ℝ} (u : y ∈ C.D) :
    (C.a y^2*C.H y)^2 = P.source.curvedSquared Λ κ k (C.a y) := by
  rw [Fluid.curvedSquared,Fluid.squared]
  have s := r.law y u
  rw [stress,(r.toMotion.components u).1,(r.toMotion.components u).2] at s
  have l := ((Represents.sectional_law e _ _ _ _).mp s).1
  have i : C.a y*(C.a y)⁻¹ = 1 := mul_inv_cancel₀ (C.space y u).ne'
  simp only [Fluid.density] at l
  linear_combination (C.a y^4/3)*l + ((κ/3)*(P.source.A*C.a y*((C.a y*(C.a y)⁻¹)^2 +
    C.a y*(C.a y)⁻¹ + 1) + P.source.B*((C.a y*(C.a y)⁻¹)^3 + (C.a y*(C.a y)⁻¹)^2 +
    C.a y*(C.a y)⁻¹ + 1)) - k*C.a y^2*(C.a y*(C.a y)⁻¹ + 1))*i

/-- Two natural responses in homogeneous spaces of curvatures `k₁` and `k₂`, whose histories
are sourced by the same clocks and agree in proper time at three positive light times. Then
the couplings, the vacuum terms and the curvatures agree, and the two histories agree in proper
time at every positive light time. -/
theorem Curved.three_events {T₁ T₂ : Natural} {Λ₁ κ₁ k₁ Λ₂ κ₂ k₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Curved k₁ T₁ C₁ f₁ g₁) (r₂ : P.Curved k₂ T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ s₂ m₁ m₂ t₁ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (um₁ : m₁ ∈ C₁.D)
    (um₂ : m₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (sm : C₁.η s₁ < C₁.η m₁) (mt : C₁.η m₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηm : C₁.η m₁ = C₂.η m₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τm : C₁.τ m₁ = C₂.τ m₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    κ₁ = κ₂ ∧ Λ₁ = Λ₂ ∧ k₁ = k₂ ∧
      ∀ v₁ v₂, v₁ ∈ C₁.D → v₂ ∈ C₂.D → 0 < C₁.η v₁ → C₁.η v₁ = C₂.η v₂ →
        C₁.τ v₁ = C₂.τ v₂ := by
  obtain ⟨ρ₁,ρ₂,ρ₃,o,l₁,l₂,h₁,h₂,h₃⟩ := History.three_meets (fun _ u => r₁.speed e₁ u)
    (fun _ u => r₂.speed e₂ u) us₁ us₂ um₁ um₂ ut₁ ut₂ x₀ sm mt ηs ηm ηt τs τm τt
  simp only [Fluid.curvedSquared,Fluid.squared] at h₁ h₂ h₃
  obtain ⟨a,b,c⟩ := gap_roots (α := (κ₂ - κ₁)/3) (β := k₁ - k₂) (γ := (Λ₂ - Λ₁)/3)
    P.source.dust P.source.radiation (by linarith : (0:ℝ) < ρ₁) l₁ l₂
    (by linear_combination (-1)*h₁) (by linear_combination (-1)*h₂)
    (by linear_combination (-1)*h₃)
  have κe : κ₁ = κ₂ := by linarith
  have Λe : Λ₁ = Λ₂ := by linarith
  have ke : k₁ = k₂ := by linarith
  refine ⟨κe,Λe,ke,fun v₁ v₂ uv₁ uv₂ v₀ ηv => ?_⟩
  subst κe Λe ke
  exact History.agree (fun _ u => r₁.speed e₁ u) (fun _ u => r₂.speed e₂ u) uv₁ uv₂ v₀ ηv

/-- Two natural responses in homogeneous spaces of curvatures `k₁` and `k₂`, whose histories
are sourced by the same clocks and agree in proper time at two positive light times. At every
later light time the larger vacuum term gives the larger proper time, whatever the couplings and
curvatures. Equal vacuum terms force equal couplings, equal curvatures and equal proper times. -/
theorem Curved.two_events {T₁ T₂ : Natural} {Λ₁ κ₁ k₁ Λ₂ κ₂ k₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Curved k₁ T₁ C₁ f₁ g₁) (r₂ : P.Curved k₂ T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ s₂ m₁ m₂ t₁ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (um₁ : m₁ ∈ C₁.D)
    (um₂ : m₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (sm : C₁.η s₁ < C₁.η m₁) (mt : C₁.η m₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηm : C₁.η m₁ = C₂.η m₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τm : C₁.τ m₁ = C₂.τ m₂) :
    (Λ₁ < Λ₂ → C₁.τ t₁ < C₂.τ t₂) ∧
      (Λ₁ = Λ₂ → κ₁ = κ₂ ∧ k₁ = k₂ ∧ C₁.τ t₁ = C₂.τ t₂) := by
  have v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = P.source.curvedSquared Λ₁ κ₁ k₁ (C₁.a t) :=
    fun _ u => r₁.speed e₁ u
  have v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = P.source.curvedSquared Λ₂ κ₂ k₂ (C₂.a t) :=
    fun _ u => r₂.speed e₂ u
  constructor
  · intro l
    refine History.overtakes_two v₁ v₂ (fun ρ₁ ρ₂ x o l₁₂ l₂x f₁ f₂ => ?_) us₁ us₂ um₁ um₂
      ut₁ ut₂ x₀ sm mt ηs ηm ηt τs τm
    simp only [Fluid.curvedSquared,Fluid.squared] at f₁ f₂ ⊢
    have q := gap_sign (α := (κ₂ - κ₁)/3) (β := k₁ - k₂) (γ := (Λ₂ - Λ₁)/3)
      P.source.dust P.source.radiation (by linarith : (0:ℝ) < ρ₁) l₁₂
      (by linear_combination (-1)*f₁) (by linear_combination (-1)*f₂) (by linarith) l₂x
    linarith
  · intro l
    subst l
    obtain ⟨ρ₁,ρ₂,o,l₁₂,f₁,f₂⟩ := History.two_meets v₁ v₂ us₁ us₂ um₁ um₂ x₀ sm ηs ηm τs τm
    simp only [Fluid.curvedSquared,Fluid.squared] at f₁ f₂
    obtain ⟨a,b⟩ := gap_pair (α := (κ₂ - κ₁)/3) (β := k₁ - k₂) P.source.dust
      P.source.radiation (by linarith : (0:ℝ) < ρ₁) l₁₂
      (by linear_combination (-1)*f₁) (by linear_combination (-1)*f₂)
    have κe : κ₁ = κ₂ := by linarith
    have ke : k₁ = k₂ := by linarith
    refine ⟨κe,ke,?_⟩
    subst κe ke
    exact History.agree v₁ v₂ ut₁ ut₂ ((x₀.trans sm).trans mt) ηt

/-- In flat space, two natural responses whose histories are sourced by the same clocks and
agree in proper time at two positive light times have equal couplings and vacuum terms, and the
two histories agree in proper time at every positive light time. -/
theorem Coupled.two_events {T₁ T₂ : Natural} {Λ₁ κ₁ Λ₂ κ₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Coupled T₁ C₁ f₁ g₁) (r₂ : P.Coupled T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ s₂ t₁ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (st : C₁.η s₁ < C₁.η t₁)
    (ηs : C₁.η s₁ = C₂.η s₂) (ηt : C₁.η t₁ = C₂.η t₂)
    (τs : C₁.τ s₁ = C₂.τ s₂) (τt : C₁.τ t₁ = C₂.τ t₂) :
    κ₁ = κ₂ ∧ Λ₁ = Λ₂ ∧
      ∀ v₁ v₂, v₁ ∈ C₁.D → v₂ ∈ C₂.D → 0 < C₁.η v₁ → C₁.η v₁ = C₂.η v₂ →
        C₁.τ v₁ = C₂.τ v₂ := by
  have I := r₁.identify r₂ e₁ e₂ us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st
  have J := r₂.identify r₁ e₂ e₁ us₂ ut₂ us₁ ut₁ (by rwa [← ηs]) ηs.symm τs.symm ηt.symm
    (by rwa [← ηs,← ηt])
  have Λe : Λ₁ = Λ₂ := by
    rcases lt_trichotomy Λ₁ Λ₂ with h | h | h
    · exact absurd τt (I.1 h).ne
    · exact h
    · exact absurd τt.symm (J.1 h).ne
  have κe := I.2.1 Λe
  refine ⟨κe,Λe,fun v₁ v₂ uv₁ uv₂ v₀ ηv => ?_⟩
  subst κe Λe
  exact History.agree (fun _ u => r₁.speed e₁ u) (fun _ u => r₂.speed e₂ u) uv₁ uv₂ v₀ ηv

/-- A coupled history in flat space is a curved one with `k = 0`. -/
theorem Coupled.curved (r : P.Coupled T C f g) : P.Curved 0 T C f g :=
  ⟨r.toMotion,fun t u => by
    rw [zero_div,add_zero]
    exact r.law t u⟩

end Pair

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
