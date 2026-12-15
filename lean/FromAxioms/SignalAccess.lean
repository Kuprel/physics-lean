import FromAxioms.Causality

/-!
# From signals to timelike order

A signal is one direct trip. We can either send at every speed strictly
below c, or send light at c in every direction. In the latter experiment a
relay reaches the interior of the future cone exactly when two trips work
and one does not. This uses no continuity assumption on changes of frame.

The signal bound alone would allow an empty set of trips. Availability of
the indicated velocities and agreement on what counts as a direct trip
are operational inputs. One spatial dimension suffices for the relay.
The affine rigidity theorem used after that needs at least two.
-/

namespace FromAxioms.SignalAccess
open Causality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℝ} {p q : E × ℝ}

noncomputable section

/-- A trip of positive duration with one allowed constant velocity. -/
def Trip (allowed : ℝ → Prop) (p q : E × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ v : E, allowed ‖v‖ ∧ q - p = (t • v, t)

theorem trip_iff (allowed : ℝ → Prop) :
    Trip allowed p q ↔ 0 < (q-p).2 ∧ allowed (‖(q-p).1‖ / (q-p).2) := by
  constructor
  · rintro ⟨t,ht,v,hv,h⟩
    rw [h]
    simpa [norm_smul, Real.norm_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne', ht] using hv
  · rintro ⟨ht, hv⟩
    refine ⟨_,ht,(q-p).2⁻¹ • (q-p).1,?_,?_⟩
    · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
    · rw [smul_inv_smul₀ ht.ne']

theorem slow_iff (hc : 0 < c) :
    Trip (· < c) p q ↔ BeforeC c p q := by
  rw [trip_iff, BeforeC]
  constructor
  · exact fun h => (div_lt_iff₀ h.1).mp h.2
  · intro h
    have ht := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h) hc.le
    exact ⟨ht, (div_lt_iff₀ ht).mpr h⟩

/-- An oriented light signal, with no zero-duration trips. -/
abbrev Flash (c : ℝ) (p q : E × ℝ) := Trip (· = c) p q

theorem flash_iff :
    Flash c p q ↔ 0 < (q-p).2 ∧ ‖(q-p).1‖ = c * (q-p).2 := by
  rw [Flash, trip_iff]
  exact and_congr_right fun ht => div_eq_iff ht.ne'

/-- A relay followed by a second trip, but no direct signal. -/
def Relay (send : E × ℝ → E × ℝ → Prop) (p q : E × ℝ) : Prop :=
  (∃ r, send p r ∧ send r q) ∧ ¬ send p q

/-- Choose a direction even when the two spatial positions coincide. -/
theorem direction [Nontrivial E] (x : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ‖x‖ • e = x := by
  by_cases hx : x = 0
  · obtain ⟨y,hy⟩ := exists_ne (0 : E)
    exact ⟨‖y‖⁻¹ • y, norm_smul_inv_norm hy, by simp [hx]⟩
  exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x⟩

/-- Go past the receiver along the line of separation, then return.
The two path lengths are (c Δt + d)/2 and (c Δt - d)/2. -/
theorem two_flashes [Nontrivial E] (hc : 0 < c) (h : BeforeC c p q) :
    ∃ r, Flash c p r ∧ Flash c r q := by
  unfold BeforeC at h
  obtain ⟨e, he, hx⟩ := direction (q-p).1
  let a := (c * (q-p).2 + ‖(q-p).1‖) / 2
  let b := (c * (q-p).2 - ‖(q-p).1‖) / 2
  have ha : 0 < a := by unfold a; linarith [norm_nonneg (q-p).1]
  have hb : 0 < b := by unfold b; linarith
  have hab : a - b = ‖(q-p).1‖ := by dsimp [a,b]; ring
  have ht : (q-p).2 - a/c = b/c := by
    dsimp [a,b]; field_simp; ring
  refine ⟨p + (a • e,a/c), flash_iff.mpr ?_, flash_iff.mpr ?_⟩
  · rw [add_sub_cancel_left]
    exact ⟨div_pos ha hc, by simp [norm_smul, he, Real.norm_of_nonneg ha.le, mul_div_cancel₀ _ hc.ne']⟩
  · have hz : (q-p).1 - a • e = (-b) • e := by
      calc
        _ = (a-b) • e - a • e := by rw [hab, hx]
        _ = _ := by rw [sub_smul, neg_smul]; abel
    rw [← sub_sub, Prod.snd_sub, Prod.fst_sub, ht, hz]
    exact ⟨div_pos hb hc, by simp [norm_smul, he, Real.norm_of_nonneg hb.le, mul_div_cancel₀ _ hc.ne']⟩

theorem relay_iff [Nontrivial E] (hc : 0 < c) :
    Relay (Flash c) p q ↔ BeforeC c p q := by
  constructor
  · rintro ⟨⟨r, h₁,h₂⟩, direct⟩
    obtain ⟨t₁,d₁⟩ := flash_iff.mp h₁
    obtain ⟨t₂,d₂⟩ := flash_iff.mp h₂
    have eq : q-p = (q-r) + (r-p) := by abel
    have ht : 0 < (q-p).2 := by rw [eq, Prod.snd_add]; exact add_pos t₂ t₁
    apply lt_of_le_of_ne
    · rw [eq, Prod.fst_add, Prod.snd_add, mul_add, ← d₂, ← d₁]
      exact norm_add_le _ _
    · exact fun h => direct (flash_iff.mpr ⟨ht,h⟩)
  · exact fun h => ⟨two_flashes hc h, fun h' => h.ne (flash_iff.mp h').2⟩

/-- The frames agree on one signal protocol. The operational rule only
requires preservation in the forward direction for each group element. -/
structure Signals (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ)))
    (send : E × ℝ → E × ℝ → Prop) : Prop where
  speed : 0 < c
  access : send = Trip (· < c) ∨ send = Flash c
  agreement : ∀ g ∈ G, ∀ p q, send p q → send (g p) (g q)

variable {G : Subgroup (Equiv.Perm (E × ℝ))} {send : E × ℝ → E × ℝ → Prop}

theorem Signals.influence [Nontrivial E] (h : Signals c G send)
    (g : Equiv.Perm (E × ℝ)) (hg : g ∈ G) (p q : E × ℝ) :
    BeforeC c p q → BeforeC c (g p) (g q) := by
  have f := h.agreement g hg
  have i := h.agreement g⁻¹ (G.inv_mem hg)
  rcases h.access with eq | eq
  · rw [eq] at f
    simpa only [slow_iff h.speed] using f p q
  · rw [eq] at f i
    rw [← relay_iff h.speed, ← relay_iff h.speed]
    rintro ⟨⟨r,h₁,h₂⟩, hn⟩
    refine ⟨⟨g r,f _ _ h₁,f _ _ h₂⟩, fun a => hn ?_⟩
    simpa using i _ _ a

theorem Signals.order [Nontrivial E] (h : Signals c G send)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) (p q : E × ℝ) :
    BeforeC c p q ↔ BeforeC c (g p) (g q) :=
  ⟨h.influence g hg p q, fun a => by
    simpa using h.influence g⁻¹ (G.inv_mem hg) _ _ a⟩

end
end FromAxioms.SignalAccess
