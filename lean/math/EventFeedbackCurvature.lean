import math.EventFeedbackVacuum

/-!
# The held-out return reads the sign of the spatial curvature

A homogeneous isotropic space may be curved. With curvature `k` the
sectional curvature of spatial planes is `H^2 + k/a^2`, while the timelike
one stays `-(K+H^2)`. The second jet with these two parameters has the
Einstein tensor `3(H^2+k/a^2)` and `-2K-3H^2-k/a^2` on the diagonal. Under
any natural response with constants `Λ` and `κ`, the rate of `a^2 H`
against light time becomes `κA/6 + 2Λa^3/3 - ka`.

The comparison with the flat calibrated cubic then runs as for the
vacuum term alone. Fit the cubic to proper time at one event. At every
later event proper time is ahead of it when `Λ ≥ 0` and `k ≤ 0`, not both
zero, and behind it when `Λ ≤ 0` and `k ≥ 0`, not both zero. An open space
acts on the forecast like a positive vacuum term and a closed space like
a negative one.

In the example with the calibrated response, the fourth return exceeds
`601/625` exactly when space is open, equals it exactly when space is flat
and falls below it exactly when space is closed.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The second jet with timelike sectional curvature `-P` and spacelike
sectional curvature `Q`. -/
def sectionalJet (P Q : ℝ) : Jet :=
  ⟨fun i j k l =>
    if i = j ∧ k = l then
      if i = 0 then 0 else if k = 0 then 2*P else -Q
    else 0,by
      constructor
      · intro i j k l
        by_cases e : i = j
        · subst j; rfl
        simp [e,Ne.symm e]
      intro i j k l
      by_cases e : k = l
      · subst l; rfl
      simp [e,Ne.symm e]⟩

theorem jet_sectional (H K : ℝ) : jet H K = sectionalJet (K+H^2) (H^2) := rfl

set_option maxHeartbeats 1800000 in
theorem ricci_sectional (P Q : ℝ) :
    ricci (sectionalJet P Q) = diagonal (-3*P) (P+2*Q) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci,riemann_formula,sectionalJet,diagonal,Lovelock.sign,Fin.sum_univ_four] <;> ring

theorem scalar_sectional (P Q : ℝ) : scalar (sectionalJet P Q) = 6*(P+Q) := by
  simp [scalar,ricci_sectional,diagonal,Lovelock.sign,Fin.sum_univ_four]
  ring

theorem einstein_sectional (P Q : ℝ) :
    einstein (sectionalJet P Q) = diagonal (3*Q) (-2*P-Q) := by
  funext i j
  rw [einstein,ricci_sectional,scalar_sectional]
  by_cases p : i = j
  · subst j
    simp [diagonal,eta,Lovelock.sign]
    split <;> ring
  simp [diagonal,eta,p]

variable {T : Natural} {Λ κ : ℝ}

/-- Any natural response with constants `Λ` and `κ`, on the jet with two
sectional curvatures and diagonal stress. -/
theorem Represents.sectional_law (e : T.Represents Λ κ) (P Q ρ p : ℝ) :
    T.components (sectionalJet P Q) = diagonal ρ p ↔
      3*Q = κ*ρ + Λ ∧ 2*P + Q = Λ - κ*p := by
  rw [e _ _]
  simp only [einstein_sectional]
  constructor
  · intro h
    have a := h 0 0
    have b := h 1 1
    simp [diagonal,eta,Lovelock.sign] at a b
    constructor <;> linarith
  rintro ⟨a,b⟩ i j
  by_cases c : i = j
  · subst j
    by_cases z : i = 0
    · simp [diagonal,eta,Lovelock.sign,z]
      linarith
    · simp [diagonal,eta,Lovelock.sign,z]
      linarith
  simp [diagonal,eta,c]

namespace Pair
variable {P : Pair} {C : History} {f g : ℝ → Spin} {k : ℝ}

/-- Two clocks whose mean energy sources a homogeneous expansion of a space
with curvature `k` through the response `T`. -/
structure Curved (P : Pair) (k : ℝ) (T : Natural) (C : History) (f g : ℝ → Spin)
    : Prop extends Motion P C f g where
  law : ∀ t ∈ C.D, T.components (sectionalJet (C.K t+C.H t^2) (C.H t^2+k/C.a t^2)) =
    P.stress (f t) (g t) (C.a t)

/-- A flat space gives the coupled histories of the earlier modules. -/
theorem Curved.flat (r : P.Curved 0 T C f g) : P.Coupled T C f g :=
  ⟨r.toMotion,fun t u => by
    have s := r.law t u
    rw [zero_div,add_zero] at s
    exact s⟩

/-- Under any natural response, the launch values satisfy the constraint
with curvature. -/
theorem Curved.launch_law (r : P.Curved k T C f g) (e : T.Represents Λ κ) :
    3*(C.H 0^2 + k) = κ*(P.source.A+P.source.B) + Λ := by
  have s := r.law 0 C.launch
  rw [stress,(r.toMotion.components C.launch).1,(r.toMotion.components C.launch).2,C.size0,
    P.at_launch.1,P.at_launch.2,one_pow,div_one] at s
  exact ((Represents.sectional_law e _ _ _ _).mp s).1

/-- Under any natural response, `a^3 (2H^2+K)` is `κA/6 + 2Λa^3/3 - ka` at every event. -/
theorem Curved.rate_law (r : P.Curved k T C f g) (e : T.Represents Λ κ) {y : ℝ}
    (u : y ∈ C.D) :
    C.a y^3*(2*C.H y^2+C.K y) = κ*P.source.A/6 + 2*Λ*C.a y^3/3 - k*C.a y := by
  have s := r.law y u
  rw [stress,(r.toMotion.components u).1,(r.toMotion.components u).2] at s
  obtain ⟨l₁,l₂⟩ := (Represents.sectional_law e _ _ _ _).mp s
  have i : C.a y*(C.a y)⁻¹ = 1 := mul_inv_cancel₀ (C.space y u).ne'
  simp only [Fluid.density,Fluid.pressure] at l₁ l₂
  linear_combination (C.a y^3/6)*l₁ + (C.a y^3/2)*l₂ +
    ((κ*P.source.A/6)*(C.a y^2*(C.a y)⁻¹^2 + C.a y*(C.a y)⁻¹ + 1) -
      k*C.a y*(C.a y*(C.a y)⁻¹ + 1))*i

/-- The drifts from the flat calibrated cubic, with curvature. -/
theorem Curved.drift (r : P.Curved k T C f g) (e : T.Represents Λ κ) (h : ℝ) {y : ℝ}
    (u : y ∈ C.D) :
    HasDerivAt (fun x => C.τ x - P.source.time h (C.η x))
      (C.N y/C.a y*(C.a y - P.source.scale h (C.η y))) y ∧
    HasDerivAt (fun x => C.a x - P.source.scale h (C.η x))
      (C.N y/C.a y*(C.a y^2*C.H y - P.source.rise h (C.η y))) y ∧
    HasDerivAt (fun x => C.a x^2*C.H x - P.source.rise h (C.η x))
      (C.N y/C.a y*(κ*P.source.A/6 + 2*Λ*C.a y^3/3 - k*C.a y -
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

/-- Under any natural response in a space of curvature `k`, fit the flat
calibrated cubic with a nonnegative initial rate to proper time at one event.
At every later event proper time is ahead of the cubic when `Λ ≥ 0` and
`k ≤ 0`, not both zero, and behind it when `Λ ≤ 0` and `k ≥ 0`, not both zero. -/
theorem Curved.departure (r : P.Curved k T C f g) (e : T.Represents Λ κ) {h : ℝ}
    (h₀ : 0 ≤ h) {s t : ℝ} (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s)
    (st : C.η s < C.η t) (fit : C.τ s = P.source.time h (C.η s)) :
    (0 ≤ Λ → k ≤ 0 → (0 < Λ ∨ k < 0) → P.source.time h (C.η t) < C.τ t) ∧
    (Λ ≤ 0 → 0 ≤ k → (Λ < 0 ∨ 0 < k) → C.τ t < P.source.time h (C.η t)) := by
  have A₀ := P.source.dust
  have B₀ := P.source.radiation
  have H₀ := C.expanding 0 C.launch
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact x₀)
  have st' : s < t := (C.light_increases.lt_iff_lt us ut).mp st
  have sub : Icc 0 t ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch ut
  have d := fun y (hy : y ∈ Icc 0 t) => r.drift e h (sub hy)
  have w₀ : ∀ y ∈ Icc 0 t, 0 < C.N y/C.a y := fun y hy =>
    div_pos (C.lapse y (sub hy)) (C.space y (sub hy))
  have up : ∀ y₁ ∈ Icc 0 t, ∀ y₂ ∈ Icc 0 t, y₁ < y₂ →
      C.a y₁ < C.a y₂ ∧ C.a y₁^3 < C.a y₂^3 := fun y₁ h₁ y₂ h₂ lt => by
    have a := C.size_increases (sub h₁) (sub h₂) lt
    exact ⟨a,pow_lt_pow_left₀ a (C.space y₁ (sub h₁)).le (by norm_num)⟩
  have z₀ : C.τ 0 - P.source.time h (C.η 0) = 0 := by simp [C.proper0,C.light0,Fluid.time]
  have z₁ : C.a 0 - P.source.scale h (C.η 0) = 0 := by simp [C.size0,C.light0,Fluid.scale]
  have f₂ : C.a 0^2*C.H 0 - P.source.rise h (C.η 0) = C.H 0 - h := by
    simp [C.size0,C.light0,Fluid.rise]
  have fs : C.τ s - P.source.time h (C.η s) = 0 := by rw [fit,sub_self]
  have l := r.launch_law e
  have j : (2*(P.source.A+P.source.B))*(2*(P.source.A+P.source.B))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have key : (κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - k*C.a 0 -
      h^2*P.source.A/(2*(P.source.A+P.source.B)))*(6*(P.source.A+P.source.B)) =
      3*P.source.A*(C.H 0 - h)*(C.H 0 + h) + Λ*(3*P.source.A+4*P.source.B) -
        3*k*(P.source.A+2*P.source.B) := by
    rw [C.size0]
    linear_combination (-P.source.A)*l + (-3*h^2*P.source.A)*j
  have sum : 0 < C.H 0 + h := by linarith
  have six : (0:ℝ) < 6*(P.source.A+P.source.B) := by positivity
  constructor
  · intro Λp kn n
    have m : StrictMonoOn (fun y => κ*P.source.A/6 + 2*Λ*C.a y^3/3 - k*C.a y -
        h^2*P.source.A/(2*(P.source.A+P.source.B))) (Icc 0 t) := by
      intro y₁ h₁ y₂ h₂ lt
      obtain ⟨a,c⟩ := up y₁ h₁ y₂ h₂ lt
      show κ*P.source.A/6 + 2*Λ*C.a y₁^3/3 - k*C.a y₁ -
          h^2*P.source.A/(2*(P.source.A+P.source.B)) <
        κ*P.source.A/6 + 2*Λ*C.a y₂^3/3 - k*C.a y₂ -
          h^2*P.source.A/(2*(P.source.A+P.source.B))
      have c₁ := mul_le_mul_of_nonneg_left c.le Λp
      have c₂ := mul_le_mul_of_nonpos_left a.le kn
      rcases n with n | n
      · linarith [mul_lt_mul_of_pos_left c n]
      · linarith [mul_lt_mul_of_neg_left a n]
    have start : 0 < C.a 0^2*C.H 0 - P.source.rise h (C.η 0) →
        0 < κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - k*C.a 0 -
          h^2*P.source.A/(2*(P.source.A+P.source.B)) := by
      intro p
      rw [f₂] at p
      have n₁ := mul_pos (mul_pos (mul_pos three_pos A₀) p) sum
      have n₂ : 0 ≤ Λ*(3*P.source.A+4*P.source.B) := mul_nonneg Λp (by positivity)
      have n₃ : 0 ≤ (-k)*(3*(P.source.A+2*P.source.B)) :=
        mul_nonneg (neg_nonneg.mpr kn) (by positivity)
      by_contra! c
      linarith [mul_nonpos_of_nonpos_of_nonneg c six.le]
    have res := chain s₀ st' (fun y hy => (d y hy).1) (fun y hy => (d y hy).2.1)
      (fun y hy => (d y hy).2.2) w₀ m z₀ z₁ start fs
    exact sub_pos.mp res
  · intro Λn kp n
    have m : StrictMonoOn (fun y => -(κ*P.source.A/6 + 2*Λ*C.a y^3/3 - k*C.a y -
        h^2*P.source.A/(2*(P.source.A+P.source.B)))) (Icc 0 t) := by
      intro y₁ h₁ y₂ h₂ lt
      obtain ⟨a,c⟩ := up y₁ h₁ y₂ h₂ lt
      show -(κ*P.source.A/6 + 2*Λ*C.a y₁^3/3 - k*C.a y₁ -
          h^2*P.source.A/(2*(P.source.A+P.source.B))) <
        -(κ*P.source.A/6 + 2*Λ*C.a y₂^3/3 - k*C.a y₂ -
          h^2*P.source.A/(2*(P.source.A+P.source.B)))
      have c₁ := mul_le_mul_of_nonpos_left c.le Λn
      have c₂ := mul_le_mul_of_nonneg_left a.le kp
      rcases n with n | n
      · linarith [mul_lt_mul_of_neg_left c n]
      · linarith [mul_lt_mul_of_pos_left a n]
    have start : 0 < -(C.a 0^2*C.H 0 - P.source.rise h (C.η 0)) →
        0 < -(κ*P.source.A/6 + 2*Λ*C.a 0^3/3 - k*C.a 0 -
          h^2*P.source.A/(2*(P.source.A+P.source.B))) := by
      intro p
      rw [f₂] at p
      have n₁ := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos three_pos A₀)
        (neg_pos.mp p)) sum
      have n₂ : Λ*(3*P.source.A+4*P.source.B) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg Λn (by positivity)
      have n₃ : 0 ≤ k*(3*(P.source.A+2*P.source.B)) := mul_nonneg kp (by positivity)
      by_contra! c
      linarith [mul_nonneg (neg_nonpos.mp c) six.le]
    have res := chain s₀ st'
      (fun y hy => ((d y hy).1.neg).congr_deriv (neg_mul_eq_mul_neg _ _))
      (fun y hy => ((d y hy).2.1.neg).congr_deriv (neg_mul_eq_mul_neg _ _))
      (fun y hy => ((d y hy).2.2.neg).congr_deriv (neg_mul_eq_mul_neg _ _)) w₀ m
      (by rw [Pi.neg_apply,z₀,neg_zero]) (by rw [z₁,neg_zero]) start
      (by rw [Pi.neg_apply,fs,neg_zero])
    rw [Pi.neg_apply] at res
    exact sub_neg.mp (neg_pos.mp res)

end Pair

/-! ## The example -/

/-- The three probe readings on their half cycles give the light and proper
times they encode. -/
theorem probe_events {C : History} {f g : ℝ → Spin} {s t : ℝ} (r : probe.Motion C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    C.η s = π/3 ∧ C.τ s = 2*π/3 ∧ C.η t = 2*π/3 := by
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  refine ⟨?_,?_,?_⟩
  · have q := probe.reads (x := C.η s) (by rw [ν₁,one_mul]; exact l₀.le)
      (by rw [ν₁,one_mul]; exact l₁)
    rw [← (r.probabilities us).2,L,probe_times.1] at q
    exact q.symm
  · have q := probe.clocks (x := C.τ s) (by rw [m₃]; positivity) (by rw [m₃]; linarith)
    rw [← (r.probabilities us).1,M,probe_times.2.1] at q
    exact q.symm
  · have q := probe.reads (x := C.η t) (by rw [ν₁,one_mul]; exact b₀)
      (by rw [ν₁,one_mul]; exact b₁)
    rw [← (r.probabilities u).2,N,probe_times.2.2] at q
    exact q.symm

/-- With the matter phase on its second half cycle, the probe's matter return
lies above or below `601/625` as proper time lies above or below `20π/9`. -/
theorem probe_order {C : History} {f g : ℝ → Spin} {t : ℝ} (r : probe.Motion C f g)
    (u : t ∈ C.D) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3) :
    (20*π/9 < C.τ t → 601/625 < probe.matter.transition (f t)) ∧
    (C.τ t < 20*π/9 → probe.matter.transition (f t) < 601/625) := by
  have π₀ := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have ret : probe.matter.transition (f t) = 1 - 2*(24/25)*(1-24/25)*(1 - cos (3/4*C.τ t)) := by
    rw [(r.probabilities u).1,probe_values.1,m₃,fringe]
  constructor
  · intro a
    have c : cos (π/3) < cos (2*π - 3/4*C.τ t) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith
  · intro a
    have c : cos (2*π - 3/4*C.τ t) < cos (π/3) :=
      strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [cos_pi_div_three,cos_two_pi_sub] at c
    rw [ret]
    linarith

/-- Under any natural response in a space of curvature `k`, the fourth return
in the example lies above `601/625` when `Λ ≥ 0` and `k ≤ 0`, not both zero,
below it when `Λ ≤ 0` and `k ≥ 0`, not both zero, and at it when both vanish. -/
theorem probe_curvature {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (0 ≤ Λ → k ≤ 0 → (0 < Λ ∨ k < 0) → 601/625 < probe.matter.transition (f t)) ∧
    (Λ ≤ 0 → 0 ≤ k → (Λ < 0 ∨ 0 < k) → probe.matter.transition (f t) < 601/625) ∧
    (Λ = 0 → k = 0 → probe.matter.transition (f t) = 601/625) := by
  have π₀ := pi_pos
  obtain ⟨ηs,τs,ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have V := r.departure e (h := 5/π) (by positivity) us u (by rw [ηs]; positivity)
    (by rw [ηs,ηt]; linarith) (by rw [τs,ηs,probe_clock.1])
  rw [ηt,probe_clock.2.1] at V
  have O := probe_order r.toMotion u n₀ n₁
  refine ⟨fun a b c => O.1 (V.1 a b c),fun a b c => O.2 (V.2 a b c),fun a b => ?_⟩
  subst a
  subst b
  exact (probe_vacuum e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1.mp rfl

/-- With the calibrated response, the fourth return in the example reads the
sign of the spatial curvature. -/
theorem probe_open {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (k < 0 ↔ 601/625 < probe.matter.transition (f t)) ∧
    (k = 0 ↔ probe.matter.transition (f t) = 601/625) ∧
    (0 < k ↔ probe.matter.transition (f t) < 601/625) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  have c := probe_curvature e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N
  have neg : k < 0 → 601/625 < probe.matter.transition (f t) := fun p =>
    c.1 le_rfl p.le (Or.inr p)
  have pos : 0 < k → probe.matter.transition (f t) < 601/625 := fun p =>
    c.2.1 le_rfl p.le (Or.inr p)
  have zero : k = 0 → probe.matter.transition (f t) = 601/625 := fun p => c.2.2 rfl p
  refine ⟨⟨neg,fun p => ?_⟩,⟨zero,fun p => ?_⟩,⟨pos,fun p => ?_⟩⟩
  · rcases lt_trichotomy k 0 with q | q | q
    · exact q
    · linarith [zero q]
    · linarith [pos q]
  · rcases lt_trichotomy k 0 with q | q | q
    · linarith [neg q]
    · exact q
    · linarith [pos q]
  · rcases lt_trichotomy k 0 with q | q | q
    · linarith [neg q]
    · linarith [zero q]
    · exact q

end
end Theory.EventGeometry.Feedback
