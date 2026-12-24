import math.WilsonReflection

/-!
# The inequality for two points

For vectors x and u of a real inner product space

  (‖x+u‖^(2k) + ‖x-u‖^(2k))/2 ≤ (‖x‖² + (4k+1)‖u‖²)^k      (`two_point`).

With s = ‖x‖² + ‖u‖² and t = 2⟪x,u⟫ the left side is the even part p of (s+t)^k. The product of t and
the odd part is at most 4k‖u‖²p, by induction on k.
-/

set_option autoImplicit false

namespace Theory.WilsonTwoPoint
open scoped InnerProductSpace
noncomputable section

/-- The even part of a power, and t times the odd part. -/
theorem even_odd {s t b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (h : t^2 ≤ 4 * s * b) (k : ℕ) :
    0 ≤ ((s+t)^k + (s-t)^k) / 2 ∧ 0 ≤ t * (((s+t)^k - (s-t)^k) / 2) ∧
      t * (((s+t)^k - (s-t)^k) / 2) ≤ 4 * k * b * (((s+t)^k + (s-t)^k) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p0,q0,q1⟩ := ih
    set p := ((s+t)^k + (s-t)^k) / 2 with hp
    set q := ((s+t)^k - (s-t)^k) / 2 with hq
    have ep : ((s+t)^(k+1) + (s-t)^(k+1)) / 2 = s * p + t * q := by rw [hp,hq]; ring
    have eq : t * (((s+t)^(k+1) - (s-t)^(k+1)) / 2) = s * (t * q) + t^2 * p := by rw [hp,hq]; ring
    have sp : 0 ≤ s * p := mul_nonneg hs p0
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have a := mul_le_mul_of_nonneg_left q1 hs
    have c := mul_le_mul_of_nonneg_right h p0
    have d : 0 ≤ 4 * (k+1 : ℝ) * b := by positivity
    have e := mul_nonneg d q0
    rw [ep,eq]
    refine ⟨by linarith,add_nonneg (mul_nonneg hs q0) (mul_nonneg (sq_nonneg t) p0),?_⟩
    push_cast
    nlinarith only [a,c,e]

theorem even_le {s t b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (h : t^2 ≤ 4 * s * b) (k : ℕ) :
    ((s+t)^k + (s-t)^k) / 2 ≤ (s + 4 * k * b)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p0,_,q1⟩ := even_odd hs hb h k
    set p := ((s+t)^k + (s-t)^k) / 2 with hp
    set q := ((s+t)^k - (s-t)^k) / 2 with hq
    have ep : ((s+t)^(k+1) + (s-t)^(k+1)) / 2 = s * p + t * q := by rw [hp,hq]; ring
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have w : 0 ≤ s + 4 * k * b := by positivity
    have w' : s + 4 * k * b ≤ s + 4 * ((k+1 : ℕ) : ℝ) * b := by
      push_cast
      nlinarith only [hb]
    rw [ep]
    calc _ ≤ (s + 4 * k * b) * p := by linarith only [q1]
      _ ≤ (s + 4 * k * b) * (s + 4 * k * b)^k := mul_le_mul_of_nonneg_left ih w
      _ = (s + 4 * k * b)^(k+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_left₀ w w' _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The inequality for two points.** -/
theorem two_point (x u : E) (k : ℕ) :
    (‖x + u‖^(2*k) + ‖x - u‖^(2*k)) / 2 ≤ (‖x‖^2 + (4*k+1) * ‖u‖^2)^k := by
  have a := norm_add_sq_real x u
  have b := norm_sub_sq_real x u
  have c := abs_real_inner_le_norm x u
  have h : (2 * ⟪x,u⟫_ℝ)^2 ≤ 4 * (‖x‖^2 + ‖u‖^2) * ‖u‖^2 := by
    have d : ⟪x,u⟫_ℝ^2 ≤ (‖x‖ * ‖u‖)^2 := sq_le_sq' (abs_le.mp c).1 (abs_le.mp c).2
    nlinarith only [d,sq_nonneg (‖u‖^2)]
  have k := even_le (by positivity) (sq_nonneg _) h k
  rw [pow_mul,pow_mul,a,b]
  refine (le_of_eq ?_).trans (k.trans_eq ?_) <;> ring_nf

end
end Theory.WilsonTwoPoint
