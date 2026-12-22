import math.EventFeedbackLaunch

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

/-! ## Signs along a chain of rates -/

/-- A quantity that starts nonnegative and changes at a positive multiple of a
positive rate is positive afterwards. -/
theorem grows {f g w : ℝ → ℝ} {b : ℝ} (d : ∀ x ∈ Icc 0 b, HasDerivAt f (w x*g x) x)
    (w₀ : ∀ x ∈ Icc 0 b, 0 < w x) (g₀ : ∀ x, 0 < x → x ≤ b → 0 < g x) (f₀ : 0 ≤ f 0) :
    ∀ x, 0 < x → x ≤ b → 0 < f x := by
  intro x x₀ xb
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f (fun y => w y*g y) x₀
    (fun y hy => (d y ⟨hy.1,hy.2.trans xb⟩).continuousAt.continuousWithinAt)
    (fun y hy => d y ⟨hy.1.le,hy.2.le.trans xb⟩)
  have k : 0 < (f x - f 0)/(x - 0) := by
    rw [← e]
    exact mul_pos (w₀ c ⟨hc.1.le,hc.2.le.trans xb⟩) (g₀ c hc.1 (hc.2.le.trans xb))
  rw [lt_div_iff₀ (by linarith),zero_mul] at k
  linarith

/-- Suppose a rate stays positive after any later time where it is nonnegative.
A quantity that changes at a positive multiple of it and does not start above
zero has the same property. -/
theorem settles {f g w : ℝ → ℝ} {b : ℝ} (d : ∀ x ∈ Icc 0 b, HasDerivAt f (w x*g x) x)
    (w₀ : ∀ x ∈ Icc 0 b, 0 < w x)
    (g₀ : ∀ r x, 0 < r → r < x → x ≤ b → 0 ≤ g r → 0 < g x) (f₀ : f 0 ≤ 0) :
    ∀ r x, 0 < r → r < x → x ≤ b → 0 ≤ f r → 0 < f x := by
  intro r x r₀ rx xb fr
  have rb : r ≤ b := rx.le.trans xb
  obtain ⟨q,q₀,gq⟩ : ∃ q ∈ Ioo 0 r, 0 ≤ g q := by
    by_contra! n
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f (fun y => w y*g y) r₀
      (fun y hy => (d y ⟨hy.1,hy.2.trans rb⟩).continuousAt.continuousWithinAt)
      (fun y hy => d y ⟨hy.1.le,hy.2.le.trans rb⟩)
    have k : (f r - f 0)/(r - 0) < 0 := by
      rw [← e]
      exact mul_neg_of_pos_of_neg (w₀ c ⟨hc.1.le,hc.2.le.trans rb⟩) (n c hc)
    rw [div_lt_iff₀ (by linarith),zero_mul] at k
    linarith
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f (fun y => w y*g y) rx
    (fun y hy => (d y ⟨r₀.le.trans hy.1,hy.2.trans xb⟩).continuousAt.continuousWithinAt)
    (fun y hy => d y ⟨r₀.le.trans hy.1.le,hy.2.le.trans xb⟩)
  have k : 0 < (f x - f r)/(x - r) := by
    rw [← e]
    exact mul_pos (w₀ c ⟨r₀.le.trans hc.1.le,hc.2.le.trans xb⟩)
      (g₀ q c q₀.1 (q₀.2.trans hc.1) (hc.2.le.trans xb) gq)
  rw [lt_div_iff₀ (by linarith),zero_mul] at k
  linarith

/-- Four quantities, each changing at a positive multiple of the next, the last
one increasing. Suppose the first two vanish at the start and the third starts
positive only when the last does. If the first vanishes again at `s`, it is
positive at every later time. -/
theorem chain {f₀ f₁ f₂ f₃ w : ℝ → ℝ} {s b : ℝ} (s₀ : 0 < s) (sb : s < b)
    (d₀ : ∀ x ∈ Icc 0 b, HasDerivAt f₀ (w x*f₁ x) x)
    (d₁ : ∀ x ∈ Icc 0 b, HasDerivAt f₁ (w x*f₂ x) x)
    (d₂ : ∀ x ∈ Icc 0 b, HasDerivAt f₂ (w x*f₃ x) x)
    (w₀ : ∀ x ∈ Icc 0 b, 0 < w x) (m : StrictMonoOn f₃ (Icc 0 b))
    (z₀ : f₀ 0 = 0) (z₁ : f₁ 0 = 0) (start : 0 < f₂ 0 → 0 < f₃ 0) (fs : f₀ s = 0) :
    0 < f₀ b := by
  have b₀ : (0:ℝ) ≤ b := by linarith
  rcases le_or_gt (f₂ 0) 0 with u | u
  · have g₃ : ∀ r x, 0 < r → r < x → x ≤ b → 0 ≤ f₃ r → 0 < f₃ x := fun r x r₀ rx xb n =>
      n.trans_lt (m ⟨r₀.le,(rx.trans_le xb).le⟩ ⟨(r₀.trans rx).le,xb⟩ rx)
    exact settles d₀ w₀ (settles d₁ w₀ (settles d₂ w₀ g₃ u) z₁.le) z₀.le s b s₀ sb le_rfl fs.ge
  · exfalso
    have p₃ : ∀ x, 0 < x → x ≤ b → 0 < f₃ x := fun x x₀ xb =>
      (start u).trans (m ⟨le_rfl,b₀⟩ ⟨x₀.le,xb⟩ x₀)
    exact (grows d₀ w₀ (grows d₁ w₀ (grows d₂ w₀ p₃ u.le) z₁.ge) z₀.ge s s₀ sb.le).ne' fs

/-! ## The calibrated cubic and its rates -/

namespace Fluid
variable (F : Fluid)

/-- The rate of the scale against light time when the initial expansion rate is `h`. -/
def rise (h x : ℝ) := h + h^2*F.A*x/(2*(F.A+F.B))

theorem dtime (h x : ℝ) : HasDerivAt (F.time h) (F.scale h x) x := by
  have d := hasDerivAt_id' x
  have e : (12*(F.A+F.B))⁻¹ = (4*(F.A+F.B))⁻¹/3 := by
    rw [show (12:ℝ)*(F.A+F.B) = 3*(4*(F.A+F.B)) by ring,mul_inv (3:ℝ) (4*(F.A+F.B))]
    ring
  apply ((d.add (((d.pow 2).const_mul h).div_const 2)).add
    (((d.pow 3).const_mul (h^2*F.A)).div_const (12*(F.A+F.B)))).congr_deriv
  norm_num [scale]
  linear_combination (3*h^2*F.A*x^2)*e

theorem dscale (h x : ℝ) : HasDerivAt (F.scale h) (F.rise h x) x := by
  have d := hasDerivAt_id' x
  have e : (4*(F.A+F.B))⁻¹ = (2*(F.A+F.B))⁻¹/2 := by
    rw [show (4:ℝ)*(F.A+F.B) = 2*(2*(F.A+F.B)) by ring,mul_inv (2:ℝ) (2*(F.A+F.B))]
    ring
  apply (((d.const_mul h).const_add 1).add
    (((d.pow 2).const_mul (h^2*F.A)).div_const (4*(F.A+F.B)))).congr_deriv
  norm_num [rise]
  linear_combination (2*h^2*F.A*x)*e

theorem drise (h x : ℝ) : HasDerivAt (F.rise h) (h^2*F.A/(2*(F.A+F.B))) x :=
  ((((hasDerivAt_id' x).const_mul (h^2*F.A)).div_const (2*(F.A+F.B))).const_add h).congr_deriv
    (by ring)

end Fluid

theorem History.size_increases (C : History) : StrictMonoOn C.a C.D := by
  apply strictMonoOn_of_deriv_pos C.interval
    (fun t p => (C.da t p).continuousAt.continuousWithinAt)
  intro t p
  have u := interior_subset p
  rw [(C.da t u).deriv]
  exact mul_pos (mul_pos (C.lapse t u) (C.space t u)) (C.expanding t u)

namespace Pair
variable {P : Pair} {T : Natural} {C : History} {f g : ℝ → Spin} {Λ κ : ℝ}

/-- Under any natural response, `a^3 (2H^2+K)` is `κA/6 + 2Λa^3/3` at every event. -/
theorem Coupled.rate_law (r : P.Coupled T C f g) (e : T.Represents Λ κ) {y : ℝ}
    (u : y ∈ C.D) :
    C.a y^3*(2*C.H y^2+C.K y) = κ*P.source.A/6 + 2*Λ*C.a y^3/3 := by
  have s := r.law y u
  rw [stress,(r.toMotion.components u).1,(r.toMotion.components u).2] at s
  obtain ⟨l₁,l₂⟩ := (Represents.law e _ _ _ _).mp s
  have i : C.a y*(C.a y)⁻¹ = 1 := mul_inv_cancel₀ (C.space y u).ne'
  simp only [Fluid.density,Fluid.pressure] at l₁ l₂
  linear_combination (C.a y^3/6)*l₁ + (C.a y^3/2)*l₂ +
    (κ*P.source.A/6)*(C.a y^2*(C.a y)⁻¹^2 + C.a y*(C.a y)⁻¹ + 1)*i

/-- Measured against the calibrated cubic with initial rate `h` at the same
light time, proper time, the scale and the rate `a^2 H` each drift at the rate
of light time times the next drift. -/
theorem Coupled.drift (r : P.Coupled T C f g) (e : T.Represents Λ κ) (h : ℝ) {y : ℝ}
    (u : y ∈ C.D) :
    HasDerivAt (fun x => C.τ x - P.source.time h (C.η x))
      (C.N y/C.a y*(C.a y - P.source.scale h (C.η y))) y ∧
    HasDerivAt (fun x => C.a x - P.source.scale h (C.η x))
      (C.N y/C.a y*(C.a y^2*C.H y - P.source.rise h (C.η y))) y ∧
    HasDerivAt (fun x => C.a x^2*C.H x - P.source.rise h (C.η x))
      (C.N y/C.a y*(κ*P.source.A/6 + 2*Λ*C.a y^3/3 -
        h^2*P.source.A/(2*(P.source.A+P.source.B)))) y := by
  have l := C.light y u
  have q := mul_div_cancel₀ (C.N y) (C.space y u).ne'
  have I := r.rate_law e u
  refine ⟨((C.proper y u).sub ((P.source.dtime h (C.η y)).comp y l)).congr_deriv ?_,
    ((C.da y u).sub ((P.source.dscale h (C.η y)).comp y l)).congr_deriv ?_,
    ((C.slopes u).2.2.sub ((P.source.drise h (C.η y)).comp y l)).congr_deriv ?_⟩
  · linear_combination (-1:ℝ)*q
  · linear_combination (-(C.a y*C.H y))*q
  · linear_combination (C.N y/C.a y)*I

/-- Under any natural response, fit the calibrated cubic with a nonnegative
initial rate to proper time at one event. At every later event proper time
is ahead of the cubic when the vacuum term is positive and behind it when the
term is negative. -/
theorem Coupled.vacuum (r : P.Coupled T C f g) (e : T.Represents Λ κ) {h : ℝ} (h₀ : 0 ≤ h)
    {s t : ℝ} (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s) (st : C.η s < C.η t)
    (fit : C.τ s = P.source.time h (C.η s)) :
    (0 < Λ → P.source.time h (C.η t) < C.τ t) ∧
    (Λ < 0 → C.τ t < P.source.time h (C.η t)) := by
  have A₀ := P.source.dust
  have B₀ := P.source.radiation
  have H₀ := C.expanding 0 C.launch
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact x₀)
  have st' : s < t := (C.light_increases.lt_iff_lt us ut).mp st
  have sub : Icc 0 t ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch ut
  have d := fun y (hy : y ∈ Icc 0 t) => r.drift e h (sub hy)
  have w₀ : ∀ y ∈ Icc 0 t, 0 < C.N y/C.a y := fun y hy =>
    div_pos (C.lapse y (sub hy)) (C.space y (sub hy))
  have up : ∀ y₁ ∈ Icc 0 t, ∀ y₂ ∈ Icc 0 t, y₁ < y₂ → C.a y₁^3 < C.a y₂^3 :=
    fun y₁ h₁ y₂ h₂ lt => pow_lt_pow_left₀ (C.size_increases (sub h₁) (sub h₂) lt)
      (C.space y₁ (sub h₁)).le (by norm_num)
  have z₀ : C.τ 0 - P.source.time h (C.η 0) = 0 := by simp [C.proper0,C.light0,Fluid.time]
  have z₁ : C.a 0 - P.source.scale h (C.η 0) = 0 := by simp [C.size0,C.light0,Fluid.scale]
  have f₂ : C.a 0^2*C.H 0 - P.source.rise h (C.η 0) = C.H 0 - h := by
    simp [C.size0,C.light0,Fluid.rise]
  have fs : C.τ s - P.source.time h (C.η s) = 0 := by rw [fit,sub_self]
  have l := (r.launch_law e).1
  have j : (2*(P.source.A+P.source.B))*(2*(P.source.A+P.source.B))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have key : (κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B)))*
      (6*(P.source.A+P.source.B)) =
      3*P.source.A*(C.H 0 - h)*(C.H 0 + h) + Λ*(3*P.source.A+4*P.source.B) := by
    rw [C.size0]
    linear_combination (-P.source.A)*l + (-3*h^2*P.source.A)*j
  have sum : 0 < C.H 0 + h := by linarith
  have six : (0:ℝ) < 6*(P.source.A+P.source.B) := by positivity
  constructor
  · intro Λp
    have m : StrictMonoOn (fun y => κ*P.source.A/6 + 2*Λ*C.a y^3/3 -
        h^2*P.source.A/(2*(P.source.A+P.source.B))) (Icc 0 t) := by
      intro y₁ h₁ y₂ h₂ lt
      have c := mul_lt_mul_of_pos_left (up y₁ h₁ y₂ h₂ lt) Λp
      show κ*P.source.A/6 + 2*Λ*C.a y₁^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B)) <
        κ*P.source.A/6 + 2*Λ*C.a y₂^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B))
      linarith
    have start : 0 < C.a 0^2*C.H 0 - P.source.rise h (C.η 0) →
        0 < κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B)) := by
      intro p
      rw [f₂] at p
      have n₁ := mul_pos (mul_pos (mul_pos three_pos A₀) p) sum
      have n₂ : 0 < Λ*(3*P.source.A+4*P.source.B) := mul_pos Λp (by positivity)
      by_contra! c
      linarith [mul_nonpos_of_nonpos_of_nonneg c six.le]
    have k := chain s₀ st' (fun y hy => (d y hy).1) (fun y hy => (d y hy).2.1)
      (fun y hy => (d y hy).2.2) w₀ m z₀ z₁ start fs
    exact sub_pos.mp k
  · intro Λn
    have m : StrictMonoOn (fun y => -(κ*P.source.A/6 + 2*Λ*C.a y^3/3 -
        h^2*P.source.A/(2*(P.source.A+P.source.B)))) (Icc 0 t) := by
      intro y₁ h₁ y₂ h₂ lt
      have c := mul_lt_mul_of_neg_left (up y₁ h₁ y₂ h₂ lt) Λn
      show -(κ*P.source.A/6 + 2*Λ*C.a y₁^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B))) <
        -(κ*P.source.A/6 + 2*Λ*C.a y₂^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B)))
      linarith
    have start : 0 < -(C.a 0^2*C.H 0 - P.source.rise h (C.η 0)) →
        0 < -(κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - h^2*P.source.A/(2*(P.source.A+P.source.B))) := by
      intro p
      rw [f₂] at p
      have n₁ := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos three_pos A₀)
        (neg_pos.mp p)) sum
      have n₂ : Λ*(3*P.source.A+4*P.source.B) < 0 := mul_neg_of_neg_of_pos Λn (by positivity)
      by_contra! c
      linarith [mul_nonneg (neg_nonpos.mp c) six.le]
    have k := chain s₀ st'
      (fun y hy => ((d y hy).1.neg).congr_deriv (neg_mul_eq_mul_neg _ _))
      (fun y hy => ((d y hy).2.1.neg).congr_deriv (neg_mul_eq_mul_neg _ _))
      (fun y hy => ((d y hy).2.2.neg).congr_deriv (neg_mul_eq_mul_neg _ _)) w₀ m
      (by rw [Pi.neg_apply,z₀,neg_zero]) (by rw [z₁,neg_zero]) start
      (by rw [Pi.neg_apply,fs,neg_zero])
    rw [Pi.neg_apply] at k
    exact sub_neg.mp (neg_pos.mp k)

end Pair

end
end Theory.EventGeometry.Feedback
