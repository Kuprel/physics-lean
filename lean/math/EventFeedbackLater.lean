import math.EventFeedbackMargin

/-!
# The vacuum term read at a later event

`probe_margin` fits the calibrated cubic at the first event and reads the
sign of `Λ` from the matter return at the second. A vacuum term acts more
strongly as the scale grows, so a later event reads it more finely. Fit the
cubic instead at the second event, where the light return is `247/625` and
the matter return `601/625`. Then read the matter return at a later event
where the light return is `499/625` on the second half cycle of the light
clock, at light time `5π/3`. The calibrated history again gives `601/625`
there, now at matter phase `35π/3`.

Under any natural response in flat space this return lies above `601/625`,
on it or below it as `Λ` is positive, zero or negative. With the three
inputs known to within `1/1000`, a return above `617/625` shows `Λ > 0` and
one below `580/625` shows `Λ < 0`. In a curved space the same returns show
`Λ > 0 ∨ k < 0` and `Λ < 0 ∨ k > 0`, and under the calibrated response they
give the sign of `k`. No barrier is needed. The proofs use only the
comparison of proper time with the cubic and interval arithmetic on the
cubic.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- Under a response with no vacuum term, proper time follows the calibrated
cubic fitted at any event with positive light time. -/
theorem Pair.Coupled.cubic {P : Pair} {T : Natural} {C : History} {f g : ℝ → Spin} {κ : ℝ}
    (r : P.Coupled T C f g) (e : T.Represents 0 κ) {h : ℝ} (hpos : 0 < h) {s t : ℝ}
    (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s) (fit : C.τ s = P.source.time h (C.η s)) :
    C.τ t = P.source.time h (C.η t) := by
  have rp := (T.represents_iff 0 κ).mp e
  have κ₀ : κ ≠ 0 := left_ne_zero_of_mul_eq_one rp.1
  have v : Calibrated T κ := ⟨(mul_eq_zero.mp rp.2).resolve_left κ₀, rp.1⟩
  have l := (r.launch_law e).1
  have A₀ := P.source.dust
  have B₀ := P.source.radiation
  have H₀ := C.expanding 0 C.launch
  have q : 0 < κ*(P.source.A+P.source.B) := by
    have : 0 < 3*C.H 0^2 := by positivity
    linarith
  have k : 0 < κ := pos_of_mul_pos_left q (by positivity)
  have F := r.field k v
  have es : C.τ s = P.source.time (P.world k).h (C.η s) := by
    rw [F.1.elapsed us, P.world_time k]
  have et : C.τ t = P.source.time (P.world k).h (C.η t) := by
    rw [F.1.elapsed ut, P.world_time k]
  have a := P.source.rate_time hpos x₀
  have b := P.source.rate_time (P.world k).h_pos x₀
  rw [← fit] at a
  rw [← es] at b
  rw [et, ← a.symm.trans b]

/-- On the half cycle from `11π` to `12π` the matter return of the probe rises
with the phase. -/
theorem fringe_rises_late {z₁ z₂ : ℝ} (a₀ : 11*π ≤ z₁) (b₁ : z₂ ≤ 12*π) (h : z₁ < z₂) :
    fringe (24/25) z₁ < fringe (24/25) z₂ := by
  have e : ∀ z, cos (12*π - z) = cos z := fun z => by
    rw [show 12*π - z = ((6:ℕ):ℝ)*(2*π) - z by push_cast; ring, cos_nat_mul_two_pi_sub]
  have c : cos (12*π - z₁) < cos (12*π - z₂) :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [e, e] at c
  unfold fringe
  linarith

/-- Moving the phase `π/3` by `π/200` moves its cosine by more than `5/384`. -/
theorem sixth_window : cos (π/3+π/200) ≤ 1/2-5/384 ∧ 1/2+5/384 ≤ cos (π/3-π/200) := by
  have p₀ := pi_gt_d2
  have p₁ := pi_lt_d2
  have u₀ : 0 < π/200 := by positivity
  have s := sin_gt_sub_cube u₀
  have c₀ := cos_le_one (π/200)
  have c₁ := one_sub_sq_div_two_le_cos (x := π/200)
  have r : (1.732:ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have q₃ : (π/200)^3 < (3.15/200)^3 := pow_lt_pow_left₀ (by linarith) u₀.le (by norm_num)
  have q₂ : (π/200)^2 < (3.15/200)^2 := pow_lt_pow_left₀ (by linarith) u₀.le (by norm_num)
  have l : (0.01569:ℝ) < sin (π/200) := by linarith
  have k : 1.732*0.01569 < √3*sin (π/200) := mul_lt_mul'' r l (by norm_num) (by norm_num)
  rw [cos_add,cos_sub,cos_pi_div_three,sin_pi_div_three]
  constructor <;> nlinarith

/-- Returns within `1/1000` of `247/625` and `601/625` at one event and of
`499/625` at a later one confine the light phase on its first half cycle,
the matter phase on its second and the later light phase on its second. -/
theorem later_phases {x y z : ℝ} (x₀ : 0 ≤ x) (x₁ : x ≤ π) (y₀ : π ≤ y) (y₁ : y ≤ 2*π)
    (z₀ : π ≤ z) (z₁ : z ≤ 2*π) (N : |fringe (7/25) x - 247/625| ≤ 1/1000)
    (O : |fringe (24/25) y - 601/625| ≤ 1/1000) (Q : |fringe (7/25) z - 499/625| ≤ 1/1000) :
    (2*π/3-π/1000 ≤ x ∧ x ≤ 2*π/3+π/1000) ∧ (5*π/3-π/200 ≤ y ∧ y ≤ 5*π/3+π/200) ∧
      (5*π/3-π/1000 ≤ z ∧ z ≤ 5*π/3+π/1000) := by
  have π₀ := pi_pos
  unfold fringe at N O Q
  obtain ⟨N₀,N₁⟩ := abs_le.mp N
  obtain ⟨O₀,O₁⟩ := abs_le.mp O
  obtain ⟨Q₀,Q₁⟩ := abs_le.mp Q
  obtain ⟨w₁,w₂⟩ := third_window
  obtain ⟨v₁,v₂⟩ := sixth_window
  have hx := phase_between (a := 2*π/3-π/1000) (b := 2*π/3+π/1000) (by linarith) (by linarith)
    x₀ x₁ (by rw [show 2*π/3-π/1000 = π-(π/3+π/1000) by ring,cos_pi_sub]; linarith)
      (by rw [show 2*π/3+π/1000 = π-(π/3-π/1000) by ring,cos_pi_sub]; linarith)
  have hy := phase_between (a := π/3-π/200) (b := π/3+π/200) (z := 2*π-y) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [cos_two_pi_sub]; linarith)
      (by rw [cos_two_pi_sub]; linarith)
  have hz := phase_between (a := π/3-π/1000) (b := π/3+π/1000) (z := 2*π-z) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [cos_two_pi_sub]; linarith)
      (by rw [cos_two_pi_sub]; linarith)
  exact ⟨hx, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩

/-- With light time and proper time at the second event scaled by `π` and
known to the stated windows, the scaled expansion rate lies between `4.96`
and `5.04`. -/
theorem later_rate {X Y H : ℝ} (H₀ : 0 < H) (X₀ : 1997/3000 ≤ X) (X₁ : X ≤ 2003/3000)
    (Y₀ : 997/450 ≤ Y) (Y₁ : Y ≤ 1003/450) (e : Y = X + H*X^2/2 + 3*H^2*X^3/50) :
    124/25 ≤ H ∧ H ≤ 126/25 := by
  have X₂ : 0 < X := by linarith
  constructor
  · by_contra c
    have c' : H ≤ 124/25 := (not_le.mp c).le
    have a : X + H*X^2/2 + 3*H^2*X^3/50 ≤
        2003/3000 + 124/25*(2003/3000)^2/2 + 3*(124/25)^2*(2003/3000)^3/50 := by
      gcongr
    norm_num at a
    linarith
  · by_contra c
    have c' : 126/25 ≤ H := (not_le.mp c).le
    have a : 1997/3000 + 126/25*(1997/3000)^2/2 + 3*(126/25)^2*(1997/3000)^3/50 ≤
        X + H*X^2/2 + 3*H^2*X^3/50 := by
      gcongr
    norm_num at a
    linarith

/-- The scaled matter phase at the later event stays within `1/7` of `35/3`. -/
theorem later_forecast {Z W H : ℝ} (H₀ : 124/25 ≤ H) (H₁ : H ≤ 126/25) (Z₀ : 4997/3000 ≤ Z)
    (Z₁ : Z ≤ 5003/3000) (e : W = Z + H*Z^2/2 + 3*H^2*Z^3/50) : |3/4*W - 35/3| ≤ 1/7 := by
  have H₂ : 0 < H := by linarith
  have Z₂ : 0 < Z := by linarith
  have a : 4997/3000 + 124/25*(4997/3000)^2/2 + 3*(124/25)^2*(4997/3000)^3/50 ≤
      Z + H*Z^2/2 + 3*H^2*Z^3/50 := by
    gcongr
  have b : Z + H*Z^2/2 + 3*H^2*Z^3/50 ≤
      5003/3000 + 126/25*(5003/3000)^2/2 + 3*(126/25)^2*(5003/3000)^3/50 := by
    gcongr
  norm_num at a b
  rw [abs_le]
  constructor <;> linarith

/-- A matter phase within `π/7` of `35π/3` returns between `580/625` and `617/625`. -/
theorem later_return {z : ℝ} (h : |z - 35*π/3| ≤ π/7) :
    580/625 ≤ fringe (24/25) z ∧ fringe (24/25) z ≤ 617/625 := by
  have p₀ := pi_gt_d2
  have p₁ := pi_lt_d2
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  have e : cos (12*π - z) = cos z := by
    rw [show 12*π - z = ((6:ℕ):ℝ)*(2*π) - z by push_cast; ring, cos_nat_mul_two_pi_sub]
  have lo : cos (10*π/21) ≤ cos (12*π - z) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hi : cos (12*π - z) ≤ cos (4*π/21) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [e] at lo hi
  -- `cos (10π/21) = sin (π/42)` is at least `1/16`.
  have c₁ : 1/16 ≤ cos (10*π/21) := by
    rw [← sin_pi_div_two_sub, show π/2 - 10*π/21 = π/42 by ring]
    have s := sin_gt_sub_cube (x := π/42) (by positivity)
    have q : (π/42)^3 < (3.15/42)^3 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith
  -- `cos (4π/21) = 1 - 2 sin² (2π/21)` is at most `5/6`.
  have c₂ : cos (4*π/21) ≤ 5/6 := by
    have s := sin_gt_sub_cube (x := 2*π/21) (by positivity)
    have q : (2*π/21)^3 < (6.3/21)^3 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have l : (0.2945:ℝ) < sin (2*π/21) := by linarith
    have d : cos (4*π/21) = 1 - 2*sin (2*π/21)^2 := by
      rw [show 4*π/21 = 2*(2*π/21) by ring, cos_two_mul]
      have := sin_sq_add_cos_sq (2*π/21)
      linarith
    rw [d]
    nlinarith
  unfold fringe
  constructor <;> linarith

end
end Theory.EventGeometry.Feedback
