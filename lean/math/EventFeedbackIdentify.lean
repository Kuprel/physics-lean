import math.EventFeedbackCurvature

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

/-! ## Inverses of rising functions -/

/-- A function on `[p,q]` that is continuous and has a positive derivative inside. -/
structure Rising (f f' : ℝ → ℝ) (p q : ℝ) : Prop where
  lt : p < q
  cont : ContinuousOn f (Icc p q)
  deriv : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x
  pos : ∀ x ∈ Ioo p q, 0 < f' x

/-- The inverse of `f` on its values over `[p,q]`. -/
def invOn (f : ℝ → ℝ) (p q y : ℝ) : ℝ := Function.invFunOn f (Icc p q) y

namespace Rising
variable {f f' : ℝ → ℝ} {p q : ℝ} (R : Rising f f' p q)
include R

theorem mono : StrictMonoOn f (Icc p q) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc p q) R.cont
  intro x hx
  rw [interior_Icc] at hx
  rw [(R.deriv x hx).deriv]
  exact R.pos x hx

theorem ends : f p < f q :=
  R.mono (left_mem_Icc.2 R.lt.le) (right_mem_Icc.2 R.lt.le) R.lt

theorem maps {x : ℝ} (hx : x ∈ Icc p q) : f x ∈ Icc (f p) (f q) :=
  ⟨R.mono.monotoneOn (left_mem_Icc.2 R.lt.le) hx hx.1,
    R.mono.monotoneOn hx (right_mem_Icc.2 R.lt.le) hx.2⟩

theorem inv_mem {y : ℝ} (hy : y ∈ Icc (f p) (f q)) : invOn f p q y ∈ Icc p q :=
  Function.invFunOn_mem (intermediate_value_Icc R.lt.le R.cont hy)

theorem apply_inv {y : ℝ} (hy : y ∈ Icc (f p) (f q)) : f (invOn f p q y) = y :=
  Function.invFunOn_eq (intermediate_value_Icc R.lt.le R.cont hy)

theorem inv_apply {x : ℝ} (hx : x ∈ Icc p q) : invOn f p q (f x) = x :=
  R.mono.injOn.leftInvOn_invFunOn hx

theorem inv_mono : StrictMonoOn (invOn f p q) (Icc (f p) (f q)) := by
  intro y₁ h₁ y₂ h₂ lt
  by_contra! c
  have k := R.mono.monotoneOn (R.inv_mem h₂) (R.inv_mem h₁) c
  rw [R.apply_inv h₁,R.apply_inv h₂] at k
  linarith

theorem inv_lt {y : ℝ} (hy : y ∈ Icc (f p) (f q)) (h : y < f q) : invOn f p q y < q := by
  have k := R.inv_mono hy (right_mem_Icc.2 R.ends.le) h
  rwa [R.inv_apply (right_mem_Icc.2 R.lt.le)] at k

theorem lt_inv {y : ℝ} (hy : y ∈ Icc (f p) (f q)) (h : f p < y) : p < invOn f p q y := by
  have k := R.inv_mono (left_mem_Icc.2 R.ends.le) hy h
  rwa [R.inv_apply (left_mem_Icc.2 R.lt.le)] at k

theorem inv_cont : ContinuousOn (invOn f p q) (Icc (f p) (f q)) := by
  intro y hy
  have right : y < f q → ContinuousWithinAt (invOn f p q) (Ici y) y := fun h =>
    R.inv_mono.continuousWithinAt_right_of_exists_between
      (ordConnected_Icc.mem_nhdsGE hy (right_mem_Icc.2 R.ends.le) h) fun c hc => by
        have l := R.inv_lt hy h
        have m : min c q ∈ Icc p q :=
          ⟨(R.inv_mem hy).1.trans (le_min hc.le l.le),min_le_right _ _⟩
        exact ⟨f (min c q),R.maps m,by rw [R.inv_apply m]; exact ⟨lt_min hc l,min_le_left _ _⟩⟩
  have left : f p < y → ContinuousWithinAt (invOn f p q) (Iic y) y := fun h =>
    R.inv_mono.continuousWithinAt_left_of_exists_between
      (ordConnected_Icc.mem_nhdsLE (left_mem_Icc.2 R.ends.le) hy h) fun c hc => by
        have l := R.lt_inv hy h
        have m : max c p ∈ Icc p q :=
          ⟨le_max_right _ _,(max_le hc.le l.le).trans (R.inv_mem hy).2⟩
        exact ⟨f (max c p),R.maps m,by rw [R.inv_apply m]; exact ⟨le_max_left _ _,max_lt hc l⟩⟩
  rcases eq_or_lt_of_le hy.2 with e | e
  · exact (left (by rw [e]; exact R.ends)).mono fun z hz => by
      show z ≤ y
      rw [e]
      exact hz.2
  rcases eq_or_lt_of_le hy.1 with e' | e'
  · exact (right e).mono fun z hz => by
      show y ≤ z
      rw [← e']
      exact hz.1
  exact ((left e').union (right e)).mono fun z _ => le_total z y

theorem inv_deriv {y : ℝ} (hy : y ∈ Ioo (f p) (f q)) :
    HasDerivAt (invOn f p q) (f' (invOn f p q y))⁻¹ y := by
  have hy' := Ioo_subset_Icc_self hy
  have m : invOn f p q y ∈ Ioo p q := ⟨R.lt_inv hy' hy.1,R.inv_lt hy' hy.2⟩
  exact HasDerivAt.of_local_left_inverse
    ((R.inv_cont y hy').continuousAt (Icc_mem_nhds hy.1 hy.2))
    (R.deriv _ m) (R.pos _ m).ne'
    (Filter.eventually_of_mem (Icc_mem_nhds hy.1 hy.2) fun z hz => R.apply_inv hz)

end Rising

/-! ## Signs on an interval -/

/-- A version of `settles` on `[p,q]` that needs derivatives only inside. -/
theorem settles_on {f g : ℝ → ℝ} {p q : ℝ} (c : ContinuousOn f (Icc p q))
    (d : ∀ x ∈ Ioo p q, HasDerivAt f (g x) x)
    (g₀ : ∀ r x, p < r → r < x → x < q → 0 ≤ g r → 0 < g x) (f₀ : f p ≤ 0) :
    ∀ r x, p < r → r < x → x ≤ q → 0 ≤ f r → 0 < f x := by
  intro r x pr rx xq fr
  have rq : r < q := rx.trans_le xq
  obtain ⟨m,hm,gm⟩ : ∃ m ∈ Ioo p r, 0 ≤ g m := by
    by_contra! n
    obtain ⟨k,hk,e⟩ := exists_hasDerivAt_eq_slope f g pr
      (c.mono (Icc_subset_Icc le_rfl rq.le)) (fun y hy => d y ⟨hy.1,hy.2.trans rq⟩)
    have h : (f r - f p)/(r - p) < 0 := by rw [← e]; exact n k hk
    rw [div_lt_iff₀ (by linarith),zero_mul] at h
    linarith
  obtain ⟨k,hk,e⟩ := exists_hasDerivAt_eq_slope f g rx
    (c.mono (Icc_subset_Icc pr.le xq)) (fun y hy => d y ⟨pr.trans hy.1,hy.2.trans_le xq⟩)
  have h : 0 < (f x - f r)/(x - r) := by
    rw [← e]; exact g₀ m k hm.1 (hm.2.trans hk.1) (hk.2.trans_le xq) gm
  rw [lt_div_iff₀ (by linarith),zero_mul] at h
  linarith

/-- A version of `grows` on `[p,q]` that needs derivatives only inside. -/
theorem grows_on {f g : ℝ → ℝ} {p q : ℝ} (c : ContinuousOn f (Icc p q))
    (d : ∀ x ∈ Ioo p q, HasDerivAt f (g x) x) (g₀ : ∀ x ∈ Ioo p q, 0 < g x) (f₀ : 0 ≤ f p) :
    ∀ x, p < x → x ≤ q → 0 < f x := by
  intro x px xq
  obtain ⟨k,hk,e⟩ := exists_hasDerivAt_eq_slope f g px
    (c.mono (Icc_subset_Icc le_rfl xq)) (fun y hy => d y ⟨hy.1,hy.2.trans_le xq⟩)
  have h : 0 < (f x - f p)/(x - p) := by rw [← e]; exact g₀ k ⟨hk.1,hk.2.trans_le xq⟩
  rw [lt_div_iff₀ (by linarith),zero_mul] at h
  linarith

/-- A quantity with zero rate inside `[p,q]` keeps its starting value. -/
theorem flat_on {f g : ℝ → ℝ} {p q : ℝ} (c : ContinuousOn f (Icc p q))
    (d : ∀ x ∈ Ioo p q, HasDerivAt f (g x) x) (g₀ : ∀ x ∈ Ioo p q, g x = 0) :
    ∀ x, p < x → x ≤ q → f x = f p := by
  intro x px xq
  obtain ⟨k,hk,e⟩ := exists_hasDerivAt_eq_slope f g px
    (c.mono (Icc_subset_Icc le_rfl xq)) (fun y hy => d y ⟨hy.1,hy.2.trans_le xq⟩)
  rw [g₀ k ⟨hk.1,hk.2.trans_le xq⟩,eq_comm,div_eq_zero_iff,sub_eq_zero] at e
  rcases e with e | e
  · exact e
  · linarith

/-- For positive rates, the gap of their reciprocals has the sign of the gap of their squares. -/
theorem sign_gap {v₁ v₂ F₁ F₂ : ℝ} (p₁ : 0 < v₁) (p₂ : 0 < v₂) (e₁ : v₁^2 = F₁)
    (e₂ : v₂^2 = F₂) :
    (0 ≤ v₁⁻¹ - v₂⁻¹ ↔ 0 ≤ F₂ - F₁) ∧ (0 < v₁⁻¹ - v₂⁻¹ ↔ 0 < F₂ - F₁) := by
  have i₁ : v₁*v₁⁻¹ = 1 := mul_inv_cancel₀ p₁.ne'
  have i₂ : v₂*v₂⁻¹ = 1 := mul_inv_cancel₀ p₂.ne'
  have s : (v₁+v₂)*(v₁+v₂)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have k : v₁⁻¹ - v₂⁻¹ = (F₂ - F₁)*(v₁⁻¹*v₂⁻¹*(v₁+v₂)⁻¹) := by
    rw [← e₁,← e₂]
    linear_combination (-v₁⁻¹*((v₁+v₂)*(v₁+v₂)⁻¹))*i₂ + (v₂⁻¹*((v₁+v₂)*(v₁+v₂)⁻¹))*i₁ +
      (v₂⁻¹ - v₁⁻¹)*s
  have m : 0 < v₁⁻¹*v₂⁻¹*(v₁+v₂)⁻¹ := by positivity
  rw [k]
  exact ⟨mul_nonneg_iff_of_pos_right m,mul_pos_iff_of_pos_right m⟩

/-! ## A history against light time and against its size -/

namespace History
variable (C : History) {b : ℝ}

theorem below (u : b ∈ C.D) : Icc 0 b ⊆ C.D :=
  (convex_iff_ordConnected.mp C.interval).out C.launch u

theorem light_rising (u : b ∈ C.D) (b₀ : 0 < b) : Rising C.η (fun t => C.N t/C.a t) 0 b where
  lt := b₀
  cont := fun t ht => (C.light t (C.below u ht)).continuousAt.continuousWithinAt
  deriv := fun t ht => C.light t (C.below u (Ioo_subset_Icc_self ht))
  pos := fun t ht => div_pos (C.lapse t (C.below u (Ioo_subset_Icc_self ht)))
    (C.space t (C.below u (Ioo_subset_Icc_self ht)))

theorem size_rising (u : b ∈ C.D) (b₀ : 0 < b) :
    Rising C.a (fun t => C.N t*C.a t*C.H t) 0 b where
  lt := b₀
  cont := fun t ht => (C.da t (C.below u ht)).continuousAt.continuousWithinAt
  deriv := fun t ht => C.da t (C.below u (Ioo_subset_Icc_self ht))
  pos := fun t ht => mul_pos (mul_pos (C.lapse t (C.below u (Ioo_subset_Icc_self ht)))
    (C.space t (C.below u (Ioo_subset_Icc_self ht))))
    (C.expanding t (C.below u (Ioo_subset_Icc_self ht)))

variable (u : b ∈ C.D) (b₀ : 0 < b)
include u b₀

/-- The event before `b` at light time `y`. -/
theorem at_light {y : ℝ} (hy : y ∈ Icc 0 (C.η b)) :
    invOn C.η 0 b y ∈ Icc 0 b ∧ C.η (invOn C.η 0 b y) = y := by
  have h : y ∈ Icc (C.η 0) (C.η b) := by rwa [C.light0]
  exact ⟨(C.light_rising u b₀).inv_mem h,(C.light_rising u b₀).apply_inv h⟩

theorem light_at {t : ℝ} (ht : t ∈ Icc 0 b) : invOn C.η 0 b (C.η t) = t :=
  (C.light_rising u b₀).inv_apply ht

theorem light_at_zero : invOn C.η 0 b 0 = 0 := by
  have k := C.light_at u b₀ (left_mem_Icc.2 b₀.le)
  rwa [C.light0] at k

theorem at_light_mono : StrictMonoOn (invOn C.η 0 b) (Icc 0 (C.η b)) := by
  have m := (C.light_rising u b₀).inv_mono
  rwa [C.light0] at m

theorem at_light_cont : ContinuousOn (invOn C.η 0 b) (Icc 0 (C.η b)) := by
  have m := (C.light_rising u b₀).inv_cont
  rwa [C.light0] at m

/-- Against light time, the size grows at the rate `a^2 H`. -/
theorem size_light {y : ℝ} (hy : y ∈ Ioo 0 (C.η b)) :
    HasDerivAt (fun x => C.a (invOn C.η 0 b x))
      (C.a (invOn C.η 0 b y)^2*C.H (invOn C.η 0 b y)) y := by
  have h : y ∈ Ioo (C.η 0) (C.η b) := by rwa [C.light0]
  have m := C.below u (C.at_light u b₀ (Ioo_subset_Icc_self hy)).1
  have j : C.N (invOn C.η 0 b y)*(C.N (invOn C.η 0 b y))⁻¹ = 1 :=
    mul_inv_cancel₀ (C.lapse _ m).ne'
  refine ((C.da _ m).comp y ((C.light_rising u b₀).inv_deriv h)).congr_deriv ?_
  show C.N _*C.a _*C.H _*(C.N _/C.a _)⁻¹ = _
  rw [inv_div]
  linear_combination (C.a (invOn C.η 0 b y)^2*C.H (invOn C.η 0 b y))*j

/-- Against light time, proper time grows at the rate `a`. -/
theorem proper_light {y : ℝ} (hy : y ∈ Ioo 0 (C.η b)) :
    HasDerivAt (fun x => C.τ (invOn C.η 0 b x)) (C.a (invOn C.η 0 b y)) y := by
  have h : y ∈ Ioo (C.η 0) (C.η b) := by rwa [C.light0]
  have m := C.below u (C.at_light u b₀ (Ioo_subset_Icc_self hy)).1
  have j : C.N (invOn C.η 0 b y)*(C.N (invOn C.η 0 b y))⁻¹ = 1 :=
    mul_inv_cancel₀ (C.lapse _ m).ne'
  refine ((C.proper _ m).comp y ((C.light_rising u b₀).inv_deriv h)).congr_deriv ?_
  show C.N _*(C.N _/C.a _)⁻¹ = _
  rw [inv_div]
  linear_combination (C.a (invOn C.η 0 b y))*j

theorem size_light_cont : ContinuousOn (fun x => C.a (invOn C.η 0 b x)) (Icc 0 (C.η b)) :=
  (C.size_rising u b₀).cont.comp (C.at_light_cont u b₀) fun _ hy => (C.at_light u b₀ hy).1

theorem proper_light_cont : ContinuousOn (fun x => C.τ (invOn C.η 0 b x)) (Icc 0 (C.η b)) := by
  have c : ContinuousOn C.τ (Icc 0 b) := fun t ht =>
    (C.proper t (C.below u ht)).continuousAt.continuousWithinAt
  exact c.comp (C.at_light_cont u b₀) fun _ hy => (C.at_light u b₀ hy).1

theorem size_light_mono : StrictMonoOn (fun x => C.a (invOn C.η 0 b x)) (Icc 0 (C.η b)) :=
  fun _ h₁ _ h₂ lt => (C.size_rising u b₀).mono (C.at_light u b₀ h₁).1 (C.at_light u b₀ h₂).1
    (C.at_light_mono u b₀ h₁ h₂ lt)

/-- The event before `b` at which the size is `r`. -/
theorem at_size {r : ℝ} (hr : r ∈ Icc 1 (C.a b)) :
    invOn C.a 0 b r ∈ Icc 0 b ∧ C.a (invOn C.a 0 b r) = r := by
  have h : r ∈ Icc (C.a 0) (C.a b) := by rwa [C.size0]
  exact ⟨(C.size_rising u b₀).inv_mem h,(C.size_rising u b₀).apply_inv h⟩

theorem size_at {t : ℝ} (ht : t ∈ Icc 0 b) : invOn C.a 0 b (C.a t) = t :=
  (C.size_rising u b₀).inv_apply ht

/-- The light time at which the size reaches `r` rises with `r`. -/
theorem reach_mono : StrictMonoOn (fun r => C.η (invOn C.a 0 b r)) (Icc 1 (C.a b)) := by
  intro r₁ h₁ r₂ h₂ lt
  have m := (C.size_rising u b₀).inv_mono
  rw [C.size0] at m
  exact C.light_increases (C.below u (C.at_size u b₀ h₁).1) (C.below u (C.at_size u b₀ h₂).1)
    (m h₁ h₂ lt)

theorem reach_cont : ContinuousOn (fun r => C.η (invOn C.a 0 b r)) (Icc 1 (C.a b)) := by
  have m := (C.size_rising u b₀).inv_cont
  rw [C.size0] at m
  exact (C.light_rising u b₀).cont.comp m fun _ hr => (C.at_size u b₀ hr).1

/-- The light time to reach a size grows at the reciprocal of the rate `a^2 H`. -/
theorem reach_deriv {r : ℝ} (hr : r ∈ Ioo 1 (C.a b)) :
    HasDerivAt (fun r => C.η (invOn C.a 0 b r))
      (C.a (invOn C.a 0 b r)^2*C.H (invOn C.a 0 b r))⁻¹ r := by
  have h : r ∈ Ioo (C.a 0) (C.a b) := by rwa [C.size0]
  have m := C.below u (C.at_size u b₀ (Ioo_subset_Icc_self hr)).1
  have j : C.N (invOn C.a 0 b r)*(C.N (invOn C.a 0 b r))⁻¹ = 1 :=
    mul_inv_cancel₀ (C.lapse _ m).ne'
  refine ((C.light _ m).comp r ((C.size_rising u b₀).inv_deriv h)).congr_deriv ?_
  show C.N _/C.a _*(C.N _*C.a _*C.H _)⁻¹ = _
  linear_combination ((C.a (invOn C.a 0 b r))⁻¹^2*(C.H (invOn C.a 0 b r))⁻¹)*j

theorem reach_one : C.η (invOn C.a 0 b 1) = 0 := by
  rw [← C.size0,C.size_at u b₀ (left_mem_Icc.2 b₀.le),C.light0]

/-- The size at light time `y` lies between `1` and the size at `b`, and it is reached at
light time `y`. -/
theorem size_light_reach {y : ℝ} (hy : y ∈ Icc 0 (C.η b)) :
    C.a (invOn C.η 0 b y) ∈ Icc 1 (C.a b) ∧
      C.η (invOn C.a 0 b (C.a (invOn C.η 0 b y))) = y := by
  obtain ⟨m,e⟩ := C.at_light u b₀ hy
  have M := (C.size_rising u b₀).maps m
  rw [C.size0] at M
  exact ⟨M,by rw [C.size_at u b₀ m,e]⟩

omit u b₀

/-! ## Two histories at equal light time -/

/-- The proper time of `C₂` minus that of `C₁` at light time `x`. -/
def properGap (C₁ C₂ : History) (t₁ t₂ x : ℝ) : ℝ :=
  C₂.τ (invOn C₂.η 0 t₂ x) - C₁.τ (invOn C₁.η 0 t₁ x)

/-- The size of `C₂` minus that of `C₁` at light time `x`. -/
def sizeGap (C₁ C₂ : History) (t₁ t₂ x : ℝ) : ℝ :=
  C₂.a (invOn C₂.η 0 t₂ x) - C₁.a (invOn C₁.η 0 t₁ x)

/-- The light time at which `C₁` reaches size `r` minus that at which `C₂` does. -/
def reachGap (C₁ C₂ : History) (t₁ t₂ r : ℝ) : ℝ :=
  C₁.η (invOn C₁.a 0 t₁ r) - C₂.η (invOn C₂.a 0 t₂ r)

/-- If `B` is not ahead of `C` in size at light time `y`, then `C` reached the size of `B`
by light time `y`. -/
theorem behind {C B : History} {t b y : ℝ} (ut : t ∈ C.D) (ub : b ∈ B.D) (t₀ : 0 < t)
    (b₀ : 0 < b) (e : C.η t = B.η b) (hy : y ∈ Icc 0 (C.η t))
    (le : B.a (invOn B.η 0 b y) ≤ C.a (invOn C.η 0 t y)) :
    B.a (invOn B.η 0 b y) ∈ Icc 1 (C.a t) ∧ B.η (invOn B.a 0 b (B.a (invOn B.η 0 b y))) = y ∧
      C.η (invOn C.a 0 t (B.a (invOn B.η 0 b y))) ≤ y ∧
      (B.a (invOn B.η 0 b y) < C.a (invOn C.η 0 t y) →
        C.η (invOn C.a 0 t (B.a (invOn B.η 0 b y))) < y) := by
  obtain ⟨Cm,Ce⟩ := C.size_light_reach ut t₀ hy
  obtain ⟨Bm,Be⟩ := B.size_light_reach ub b₀ (by rwa [← e])
  have m : B.a (invOn B.η 0 b y) ∈ Icc 1 (C.a t) := ⟨Bm.1,le.trans Cm.2⟩
  exact ⟨m,Be,((C.reach_mono ut t₀).monotoneOn m Cm le).trans_eq Ce,
    fun lt => (C.reach_mono ut t₀ m Cm lt).trans_eq Ce⟩

variable {C₁ C₂ : History} {t₁ t₂ : ℝ}

theorem proper_gap (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂)
    (ηt : C₁.η t₁ = C₂.η t₂) :
    ContinuousOn (properGap C₁ C₂ t₁ t₂) (Icc 0 (C₁.η t₁)) ∧
      ∀ y ∈ Ioo 0 (C₁.η t₁), HasDerivAt (properGap C₁ C₂ t₁ t₂) (sizeGap C₁ C₂ t₁ t₂ y) y := by
  have c₂ := C₂.proper_light_cont ut₂ t₂₀
  rw [← ηt] at c₂
  exact ⟨c₂.sub (C₁.proper_light_cont ut₁ t₁₀),fun y hy =>
    (C₂.proper_light ut₂ t₂₀ (by rwa [← ηt])).sub (C₁.proper_light ut₁ t₁₀ hy)⟩

theorem proper_gap_values (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂)
    (ηt : C₁.η t₁ = C₂.η t₂) :
    properGap C₁ C₂ t₁ t₂ 0 = 0 ∧ properGap C₁ C₂ t₁ t₂ (C₁.η t₁) = C₂.τ t₂ - C₁.τ t₁ ∧
      ∀ s₁ s₂, s₁ ∈ Icc 0 t₁ → s₂ ∈ Icc 0 t₂ → C₁.η s₁ = C₂.η s₂ →
        properGap C₁ C₂ t₁ t₂ (C₁.η s₁) = C₂.τ s₂ - C₁.τ s₁ := by
  refine ⟨?_,?_,fun s₁ s₂ h₁ h₂ e => ?_⟩
  · rw [properGap,C₁.light_at_zero ut₁ t₁₀,C₂.light_at_zero ut₂ t₂₀,C₁.proper0,C₂.proper0,
      sub_self]
  · rw [properGap,C₁.light_at ut₁ t₁₀ (right_mem_Icc.2 t₁₀.le),ηt,
      C₂.light_at ut₂ t₂₀ (right_mem_Icc.2 t₂₀.le)]
  · rw [properGap,C₁.light_at ut₁ t₁₀ h₁,e,C₂.light_at ut₂ t₂₀ h₂]

/-- The gap between the light times to reach each size changes at a rate with the sign of the
gap between the squared rates. -/
theorem reach_gap {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (t₁₀ : 0 < t₁) (t₂₀ : 0 < t₂) :
    reachGap C₁ C₂ t₁ t₂ 1 = 0 ∧
    ContinuousOn (reachGap C₁ C₂ t₁ t₂) (Icc 1 (min (C₁.a t₁) (C₂.a t₂))) ∧
    ∃ w : ℝ → ℝ, ∀ r ∈ Ioo 1 (min (C₁.a t₁) (C₂.a t₂)),
      HasDerivAt (reachGap C₁ C₂ t₁ t₂) (w r) r ∧
        (0 ≤ w r ↔ 0 ≤ F₂ r - F₁ r) ∧ (0 < w r ↔ 0 < F₂ r - F₁ r) := by
  refine ⟨by rw [reachGap,C₁.reach_one ut₁ t₁₀,C₂.reach_one ut₂ t₂₀,sub_self],
    ((C₁.reach_cont ut₁ t₁₀).mono (Icc_subset_Icc le_rfl (min_le_left _ _))).sub
      ((C₂.reach_cont ut₂ t₂₀).mono (Icc_subset_Icc le_rfl (min_le_right _ _))),
    fun r => (C₁.a (invOn C₁.a 0 t₁ r)^2*C₁.H (invOn C₁.a 0 t₁ r))⁻¹ -
      (C₂.a (invOn C₂.a 0 t₂ r)^2*C₂.H (invOn C₂.a 0 t₂ r))⁻¹,fun r hr => ?_⟩
  have h₁ : r ∈ Ioo 1 (C₁.a t₁) := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have h₂ : r ∈ Ioo 1 (C₂.a t₂) := ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
  obtain ⟨m₁,e₁⟩ := C₁.at_size ut₁ t₁₀ (Ioo_subset_Icc_self h₁)
  obtain ⟨m₂,e₂⟩ := C₂.at_size ut₂ t₂₀ (Ioo_subset_Icc_self h₂)
  have d₁ := C₁.below ut₁ m₁
  have d₂ := C₂.below ut₂ m₂
  exact ⟨(C₁.reach_deriv ut₁ t₁₀ h₁).sub (C₂.reach_deriv ut₂ t₂₀ h₂),
    sign_gap (mul_pos (pow_pos (C₁.space _ d₁) 2) (C₁.expanding _ d₁))
      (mul_pos (pow_pos (C₂.space _ d₂) 2) (C₂.expanding _ d₂))
      ((v₁ _ d₁).trans (congrArg F₁ e₁)) ((v₂ _ d₂).trans (congrArg F₂ e₂))⟩

/-- Facts shared by the comparisons below: positive events, and two histories that agree in
proper time at a light time `C₁.η s₁` have equal sizes at some earlier light time `c`. -/
theorem meet {s₁ s₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (ut₁ : t₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D)
    (ut₂ : t₂ ∈ C₂.D) (x₀ : 0 < C₁.η s₁) (ηs : C₁.η s₁ = C₂.η s₂) (τs : C₁.τ s₁ = C₂.τ s₂)
    (ηt : C₁.η t₁ = C₂.η t₂) (st : C₁.η s₁ < C₁.η t₁) :
    0 < t₁ ∧ 0 < t₂ ∧ properGap C₁ C₂ t₁ t₂ (C₁.η s₁) = 0 ∧
      ∃ c ∈ Ioo 0 (C₁.η s₁), sizeGap C₁ C₂ t₁ t₂ c = 0 := by
  have t₁₀ : 0 < t₁ :=
    (C₁.light_increases.lt_iff_lt C₁.launch ut₁).mp (by rw [C₁.light0]; linarith)
  have t₂₀ : 0 < t₂ :=
    (C₂.light_increases.lt_iff_lt C₂.launch ut₂).mp (by rw [C₂.light0,← ηt]; linarith)
  have s₁₀ : 0 < s₁ :=
    (C₁.light_increases.lt_iff_lt C₁.launch us₁).mp (by rw [C₁.light0]; exact x₀)
  have s₂₀ : 0 < s₂ :=
    (C₂.light_increases.lt_iff_lt C₂.launch us₂).mp (by rw [C₂.light0,← ηs]; exact x₀)
  have s₁t : s₁ < t₁ := (C₁.light_increases.lt_iff_lt us₁ ut₁).mp st
  have s₂t : s₂ < t₂ := (C₂.light_increases.lt_iff_lt us₂ ut₂).mp (by rw [← ηs,← ηt]; exact st)
  obtain ⟨G0,-,Gs⟩ := proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt
  have Gs0 : properGap C₁ C₂ t₁ t₂ (C₁.η s₁) = 0 := by
    rw [Gs s₁ s₂ ⟨s₁₀.le,s₁t.le⟩ ⟨s₂₀.le,s₂t.le⟩ ηs,τs,sub_self]
  obtain ⟨Gc,Gd⟩ := proper_gap ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope (properGap C₁ C₂ t₁ t₂) (sizeGap C₁ C₂ t₁ t₂)
    x₀ (Gc.mono (Icc_subset_Icc le_rfl st.le)) (fun y hy => Gd y ⟨hy.1,hy.2.trans st⟩)
  rw [Gs0,G0,sub_self,zero_div] at ec
  exact ⟨t₁₀,t₂₀,Gs0,c,hc,ec⟩

/-- Two histories whose squared rates against light time are fixed functions of their sizes.
Suppose the squared rate of the second is above that of the first at every size beyond one
where it is not below. If the histories agree in proper time at one light time, the second is
ahead in proper time at every later light time. -/
theorem overtakes {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    (cross : ∀ r x, 1 < r → r < x → 0 ≤ F₂ r - F₁ r → 0 < F₂ x - F₁ x)
    {s₁ s₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (ut₁ : t₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (ηs : C₁.η s₁ = C₂.η s₂) (τs : C₁.τ s₁ = C₂.τ s₂)
    (ηt : C₁.η t₁ = C₂.η t₂) (st : C₁.η s₁ < C₁.η t₁) : C₁.τ t₁ < C₂.τ t₂ := by
  obtain ⟨t₁₀,t₂₀,Gs0,c,hc,ec⟩ := meet us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st
  obtain ⟨-,GX,-⟩ := proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨Gc,Gd⟩ := proper_gap ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨Δ1,Δc,w,Δd⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  have P := settles_on Δc (fun r hr => (Δd r hr).1)
    (fun r x r1 rx xR wr => (Δd x ⟨r1.trans rx,xR⟩).2.2.2
      (cross r x r1 rx ((Δd r ⟨r1,rx.trans xR⟩).2.1.1 wr))) Δ1.le
  have hcI : c ∈ Icc 0 (C₁.η t₁) := ⟨hc.1.le,(hc.2.trans st).le⟩
  have hcI₂ : c ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hcI
  have eqc : C₂.a (invOn C₂.η 0 t₂ c) = C₁.a (invOn C₁.η 0 t₁ c) := by
    rw [sizeGap] at ec
    linarith
  obtain ⟨-,Bec,-,-⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hcI eqc.le
  obtain ⟨-,Cec⟩ := C₁.size_light_reach ut₁ t₁₀ hcI
  have Δc0 : reachGap C₁ C₂ t₁ t₂ (C₂.a (invOn C₂.η 0 t₂ c)) = 0 := by
    rw [reachGap,Bec,eqc,Cec,sub_self]
  have one : 1 < C₂.a (invOn C₂.η 0 t₂ c) := by
    have k := C₂.size_light_mono ut₂ t₂₀ (left_mem_Icc.2 (hcI₂.1.trans hcI₂.2)) hcI₂ hc.1
    simp only [C₂.light_at_zero ut₂ t₂₀,C₂.size0] at k
    exact k
  have pos : ∀ y, c < y → y ≤ C₁.η t₁ → 0 < sizeGap C₁ C₂ t₁ t₂ y := by
    intro y cy yX
    by_contra! n
    have le : C₂.a (invOn C₂.η 0 t₂ y) ≤ C₁.a (invOn C₁.η 0 t₁ y) := by
      rw [sizeGap] at n
      linarith
    have hy : y ∈ Icc 0 (C₁.η t₁) := ⟨(hc.1.trans cy).le,yX⟩
    have hy₂ : y ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hy
    obtain ⟨m,Be,Cle,-⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hy le
    have up := C₂.size_light_mono ut₂ t₂₀ hcI₂ hy₂ cy
    have top := (C₂.size_light_reach ut₂ t₂₀ hy₂).1.2
    have k := P (C₂.a (invOn C₂.η 0 t₂ c)) (C₂.a (invOn C₂.η 0 t₂ y)) one up (le_min m.2 top)
      Δc0.ge
    rw [reachGap,Be] at k
    linarith
  obtain ⟨c',hc',ec'⟩ := exists_hasDerivAt_eq_slope (properGap C₁ C₂ t₁ t₂)
    (sizeGap C₁ C₂ t₁ t₂) st (Gc.mono (Icc_subset_Icc x₀.le le_rfl))
    (fun y hy => Gd y ⟨x₀.trans hy.1,hy.2⟩)
  have k : 0 < (properGap C₁ C₂ t₁ t₂ (C₁.η t₁) - properGap C₁ C₂ t₁ t₂ (C₁.η s₁)) /
      (C₁.η t₁ - C₁.η s₁) := by
    rw [← ec']
    exact pos c' (hc.2.trans hc'.1) hc'.2.le
  rw [GX,Gs0,lt_div_iff₀ (by linarith),zero_mul] at k
  linarith

/-- If the squared rate of the second history is above that of the first at every size, the
two histories cannot agree in proper time at a positive light time. -/
theorem separate {F₁ F₂ : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F₁ (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F₂ (C₂.a t))
    (above : ∀ r, 1 < r → 0 < F₂ r - F₁ r)
    {s₁ s₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (ut₁ : t₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (ηs : C₁.η s₁ = C₂.η s₂) (τs : C₁.τ s₁ = C₂.τ s₂)
    (ηt : C₁.η t₁ = C₂.η t₂) (st : C₁.η s₁ < C₁.η t₁) : False := by
  obtain ⟨t₁₀,t₂₀,-,c,hc,ec⟩ := meet us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st
  obtain ⟨Δ1,Δc,w,Δd⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  have P := grows_on Δc (fun r hr => (Δd r hr).1)
    (fun r hr => (Δd r hr).2.2.2 (above r hr.1)) Δ1.ge
  have hcI : c ∈ Icc 0 (C₁.η t₁) := ⟨hc.1.le,(hc.2.trans st).le⟩
  have hcI₂ : c ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hcI
  have eqc : C₂.a (invOn C₂.η 0 t₂ c) = C₁.a (invOn C₁.η 0 t₁ c) := by
    rw [sizeGap] at ec
    linarith
  obtain ⟨m,Bec,-,-⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hcI eqc.le
  obtain ⟨-,Cec⟩ := C₁.size_light_reach ut₁ t₁₀ hcI
  have one : 1 < C₂.a (invOn C₂.η 0 t₂ c) := by
    have k := C₂.size_light_mono ut₂ t₂₀ (left_mem_Icc.2 (hcI₂.1.trans hcI₂.2)) hcI₂ hc.1
    simp only [C₂.light_at_zero ut₂ t₂₀,C₂.size0] at k
    exact k
  have k := P _ one (le_min m.2 (C₂.size_light_reach ut₂ t₂₀ hcI₂).1.2)
  rw [reachGap,Bec,eqc,Cec,sub_self] at k
  exact lt_irrefl 0 k

/-- Two histories with the same squared rate as a function of size have the same proper time
at every positive light time. -/
theorem agree {F : ℝ → ℝ}
    (v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = F (C₁.a t))
    (v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = F (C₂.a t))
    (ut₁ : t₁ ∈ C₁.D) (ut₂ : t₂ ∈ C₂.D) (x₀ : 0 < C₁.η t₁) (ηt : C₁.η t₁ = C₂.η t₂) :
    C₁.τ t₁ = C₂.τ t₂ := by
  have t₁₀ : 0 < t₁ :=
    (C₁.light_increases.lt_iff_lt C₁.launch ut₁).mp (by rw [C₁.light0]; exact x₀)
  have t₂₀ : 0 < t₂ :=
    (C₂.light_increases.lt_iff_lt C₂.launch ut₂).mp (by rw [C₂.light0,← ηt]; exact x₀)
  obtain ⟨G0,GX,-⟩ := proper_gap_values ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨Gc,Gd⟩ := proper_gap ut₁ ut₂ t₁₀ t₂₀ ηt
  obtain ⟨Δ1,Δc,w,Δd⟩ := reach_gap v₁ v₂ ut₁ ut₂ t₁₀ t₂₀
  have w0 : ∀ r ∈ Ioo 1 (min (C₁.a t₁) (C₂.a t₂)), w r = 0 := fun r hr => by
    have k := Δd r hr
    rw [sub_self] at k
    exact le_antisymm (not_lt.mp fun h => lt_irrefl _ (k.2.2.mp h)) (k.2.1.mpr le_rfl)
  have F0 := flat_on Δc (fun r hr => (Δd r hr).1) w0
  have zero : ∀ r ∈ Icc 1 (min (C₁.a t₁) (C₂.a t₂)), reachGap C₁ C₂ t₁ t₂ r = 0 := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with e | e
    · rw [← e,Δ1]
    · rw [F0 r e hr.2,Δ1]
  have same : ∀ y ∈ Icc 0 (C₁.η t₁), sizeGap C₁ C₂ t₁ t₂ y = 0 := by
    intro y hy
    have hy₂ : y ∈ Icc 0 (C₂.η t₂) := by rw [← ηt]; exact hy
    rw [sizeGap,sub_eq_zero]
    rcases lt_trichotomy (C₂.a (invOn C₂.η 0 t₂ y)) (C₁.a (invOn C₁.η 0 t₁ y)) with l | l | l
    · exfalso
      obtain ⟨m,Be,-,Clt⟩ := behind ut₁ ut₂ t₁₀ t₂₀ ηt hy l.le
      have k := zero _ ⟨m.1,le_min m.2 (C₂.size_light_reach ut₂ t₂₀ hy₂).1.2⟩
      rw [reachGap,Be] at k
      linarith [Clt l]
    · exact l
    · exfalso
      obtain ⟨m,Be,-,Clt⟩ := behind ut₂ ut₁ t₂₀ t₁₀ ηt.symm hy₂ l.le
      have k := zero _ ⟨m.1,le_min (C₁.size_light_reach ut₁ t₁₀ hy).1.2 m.2⟩
      rw [reachGap,Be] at k
      linarith [Clt l]
  have k := flat_on Gc Gd (fun y hy => same y (Ioo_subset_Icc_self hy)) _ x₀ le_rfl
  rw [GX,G0,sub_eq_zero] at k
  exact k.symm

end History

/-! ## Natural responses -/

namespace Fluid
variable (F : Fluid)

/-- Under a natural response with constants `Λ` and `κ`, the squared rate of the size against
light time, as a function of the size. -/
def squared (Λ κ x : ℝ) : ℝ := (κ*(F.A*x + F.B) + Λ*x^4)/3

/-- For `Λ₁ < Λ₂`, the gap between the squared rates stays positive past any size where it is
not negative. -/
theorem crossing {Λ₁ κ₁ Λ₂ κ₂ : ℝ} (l : Λ₁ < Λ₂) :
    ∀ r x, 1 < r → r < x → 0 ≤ F.squared Λ₂ κ₂ r - F.squared Λ₁ κ₁ r →
      0 < F.squared Λ₂ κ₂ x - F.squared Λ₁ κ₁ x := by
  intro r x r1 rx hr
  have A₀ := F.dust
  have B₀ := F.radiation
  simp only [squared] at hr ⊢
  have r₀ : 0 < r := by linarith
  have x₀ : 0 < x := by linarith
  rcases le_or_gt κ₁ κ₂ with k | k
  · have a : 0 ≤ (κ₂ - κ₁)*(F.A*x + F.B) := mul_nonneg (by linarith) (by positivity)
    have b : 0 < (Λ₂ - Λ₁)*x^4 := mul_pos (by linarith) (by positivity)
    linarith
  have h3 : r^3 < x^3 := pow_lt_pow_left₀ rx r₀.le (by norm_num)
  have h4 : r^4 < x^4 := pow_lt_pow_left₀ rx r₀.le (by norm_num)
  have g : 0 < F.A*r*x*(x^3 - r^3) + F.B*(x^4 - r^4) := by
    have := mul_pos (mul_pos (mul_pos A₀ r₀) x₀) (sub_pos.2 h3)
    have := mul_pos B₀ (sub_pos.2 h4)
    linarith
  have m : 0 < (κ₁ - κ₂)*(F.A*r*x*(x^3 - r^3) + F.B*(x^4 - r^4)) := mul_pos (by linarith) g
  have e : r^4*((κ₂*(F.A*x + F.B) + Λ₂*x^4)/3 - (κ₁*(F.A*x + F.B) + Λ₁*x^4)/3) =
      x^4*((κ₂*(F.A*r + F.B) + Λ₂*r^4)/3 - (κ₁*(F.A*r + F.B) + Λ₁*r^4)/3) +
        (κ₁ - κ₂)*(F.A*r*x*(x^3 - r^3) + F.B*(x^4 - r^4))/3 := by ring
  have p : 0 < r^4*((κ₂*(F.A*x + F.B) + Λ₂*x^4)/3 - (κ₁*(F.A*x + F.B) + Λ₁*x^4)/3) := by
    rw [e]
    have := mul_nonneg (pow_nonneg x₀.le 4) hr
    linarith
  exact pos_of_mul_pos_right p (by positivity)

/-- With equal vacuum terms, the larger coupling has the larger squared rate at every size. -/
theorem above {Λ κ₁ κ₂ : ℝ} (k : κ₁ < κ₂) :
    ∀ r, 1 < r → 0 < F.squared Λ κ₂ r - F.squared Λ κ₁ r := by
  intro r r1
  have a : 0 < (κ₂ - κ₁)*(F.A*r + F.B) :=
    mul_pos (by linarith) (add_pos (mul_pos F.dust (by linarith)) F.radiation)
  simp only [squared]
  linarith

end Fluid

namespace Pair
variable {P : Pair} {T : Natural} {C : History} {f g : ℝ → Spin} {Λ κ : ℝ}

/-- Under any natural response, the squared rate of the size against light time is
`(κ(Aa+B) + Λa^4)/3`, a function of the size alone. -/
theorem Coupled.speed (r : P.Coupled T C f g) (e : T.Represents Λ κ) {y : ℝ} (u : y ∈ C.D) :
    (C.a y^2*C.H y)^2 = P.source.squared Λ κ (C.a y) := by
  rw [Fluid.squared]
  have s := r.law y u
  rw [stress,(r.toMotion.components u).1,(r.toMotion.components u).2] at s
  have l := ((Represents.law e _ _ _ _).mp s).1
  have i : C.a y*(C.a y)⁻¹ = 1 := mul_inv_cancel₀ (C.space y u).ne'
  simp only [Fluid.density] at l
  linear_combination (C.a y^4/3)*l + (κ/3)*(P.source.A*C.a y*((C.a y*(C.a y)⁻¹)^2 +
    C.a y*(C.a y)⁻¹ + 1) + P.source.B*((C.a y*(C.a y)⁻¹)^3 + (C.a y*(C.a y)⁻¹)^2 +
    C.a y*(C.a y)⁻¹ + 1))*i

/-- Two natural responses whose histories, sourced by the same clocks in flat space, agree in
proper time at one positive light time. At every later light time the larger vacuum term
gives the larger proper time. Equal vacuum terms force equal couplings and equal proper times. -/
theorem Coupled.identify {T₁ T₂ : Natural} {Λ₁ κ₁ Λ₂ κ₂ : ℝ} {C₁ C₂ : History}
    {f₁ g₁ f₂ g₂ : ℝ → Spin} (r₁ : P.Coupled T₁ C₁ f₁ g₁) (r₂ : P.Coupled T₂ C₂ f₂ g₂)
    (e₁ : T₁.Represents Λ₁ κ₁) (e₂ : T₂.Represents Λ₂ κ₂)
    {s₁ t₁ s₂ t₂ : ℝ} (us₁ : s₁ ∈ C₁.D) (ut₁ : t₁ ∈ C₁.D) (us₂ : s₂ ∈ C₂.D) (ut₂ : t₂ ∈ C₂.D)
    (x₀ : 0 < C₁.η s₁) (ηs : C₁.η s₁ = C₂.η s₂) (τs : C₁.τ s₁ = C₂.τ s₂)
    (ηt : C₁.η t₁ = C₂.η t₂) (st : C₁.η s₁ < C₁.η t₁) :
    (Λ₁ < Λ₂ → C₁.τ t₁ < C₂.τ t₂) ∧ (Λ₁ = Λ₂ → κ₁ = κ₂) ∧
      (Λ₁ = Λ₂ → C₁.τ t₁ = C₂.τ t₂) := by
  have v₁ : ∀ t ∈ C₁.D, (C₁.a t^2*C₁.H t)^2 = P.source.squared Λ₁ κ₁ (C₁.a t) :=
    fun t u => r₁.speed e₁ u
  have v₂ : ∀ t ∈ C₂.D, (C₂.a t^2*C₂.H t)^2 = P.source.squared Λ₂ κ₂ (C₂.a t) :=
    fun t u => r₂.speed e₂ u
  have kap : Λ₁ = Λ₂ → κ₁ = κ₂ := by
    intro l
    subst l
    rcases lt_trichotomy κ₁ κ₂ with k | k | k
    · exact (History.separate v₁ v₂ (P.source.above k) us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st).elim
    · exact k
    · exact (History.separate v₂ v₁ (P.source.above k) us₂ ut₂ us₁ ut₁ (by rwa [← ηs])
        ηs.symm τs.symm ηt.symm (by rwa [← ηs,← ηt])).elim
  refine ⟨fun l => History.overtakes v₁ v₂ (P.source.crossing l) us₁ ut₁ us₂ ut₂ x₀ ηs τs ηt st,
    kap,fun l => ?_⟩
  have k := kap l
  subst l
  subst k
  exact History.agree v₁ v₂ ut₁ ut₂ (x₀.trans st) ηt

end Pair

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
