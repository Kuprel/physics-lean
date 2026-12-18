import math.BTZDevelopment

/-!
# Recovering the signed radii from the two chiral rates
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

def plus (L G M J : ℝ) := L * (√(left L G M J) + √(right L G M J))
def minus (L G M J : ℝ) := L * (√(right L G M J) - √(left L G M J))

/-- Sorting the two roots fixes the orientation ambiguity. -/
structure Radii (L G M J p q : ℝ) : Prop where
  order : |q| ≤ p
  mass : p^2+q^2 = 8*G*M*L^2
  spin : p*q = 4*G*J*L

variable {L G M J p q r : ℝ}

theorem real_rates (hL : 0 < L) (hG : 0 < G) :
    |J| ≤ M*L ↔ 0 ≤ left L G M J ∧ 0 ≤ right L G M J := by
  have e : left L G M J = (2*G/L)*(M*L-J) := by unfold left; field_simp
  have f : right L G M J = (2*G/L)*(M*L+J) := by unfold right; field_simp
  rw [e,f,mul_nonneg_iff_of_pos_left (by positivity),mul_nonneg_iff_of_pos_left (by positivity),
    abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem signed (hL : 0 < L) (hG : 0 < G) (h : |J| ≤ M*L) :
    Radii L G M J (plus L G M J) (minus L G M J) := by
  obtain ⟨ha,hb⟩ := (real_rates hL hG).mp h
  have a := sq_sqrt ha
  have b := sq_sqrt hb
  constructor
  · rw [abs_le,minus,plus]
    constructor <;> nlinarith [mul_nonneg hL.le (sqrt_nonneg (left L G M J)),
      mul_nonneg hL.le (sqrt_nonneg (right L G M J))]
  · rw [plus,minus]
    have e : left L G M J + right L G M J = 4*G*M := by unfold left right; ring
    linear_combination 2*L^2*a + 2*L^2*b + 2*L^2*e
  · rw [plus,minus]
    have e : L*(right L G M J - left L G M J) = 4*G*J := by
      unfold left right; field_simp; ring
    linear_combination L^2*b - L^2*a + L*e

theorem Radii.rates (h : Radii L G M J p q) (hL : 0 < L) :
    √(left L G M J) = (p-q)/(2*L) ∧ √(right L G M J) = (p+q)/(2*L) := by
  obtain ⟨u,v⟩ := abs_le.mp h.order
  have x : left L G M J = ((p-q)/(2*L))^2 := by
    unfold left
    field_simp
    linear_combination -h.mass + 2*h.spin
  have y : right L G M J = ((p+q)/(2*L))^2 := by
    unfold right
    field_simp
    linear_combination -h.mass - 2*h.spin
  rw [x,y,sqrt_sq (by exact div_nonneg (by linarith) (by positivity)),
    sqrt_sq (by exact div_nonneg (by linarith) (by positivity))]
  exact ⟨rfl,rfl⟩

theorem Radii.unique (h : Radii L G M J p q) (hL : 0 < L) :
    p = plus L G M J ∧ q = minus L G M J := by
  obtain ⟨x,y⟩ := h.rates hL
  rw [plus,minus,x,y]
  constructor <;> field_simp <;> ring

theorem Radii.charges (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    BTZ.mass L G p q = M ∧ BTZ.spin L G p q = J := by
  rw [BTZ.mass,BTZ.spin,h.spin,h.mass]
  constructor <;> field_simp

theorem outer_boundary (hL : 0 < L) (G M J r : ℝ) :
    √(left L G M J) + √(right L G M J) < r/L ↔ plus L G M J < r := by
  rw [lt_div_iff₀ hL,plus,mul_comm]

theorem Radii.gap (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    (p-|q|)^2 = 8*G*L*(M*L-|J|) := by
  have hp := (abs_nonneg _).trans h.order
  have e := congrArg abs h.spin
  rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*G),
    abs_of_pos hL] at e
  linear_combination h.mass - 2*e + sq_abs q

theorem admissible_iff (hL : 0 < L) (hG : 0 < G) :
    |J| ≤ M*L ↔ ∃! z : ℝ × ℝ, Radii L G M J z.1 z.2 := by
  constructor
  · intro h
    refine ⟨(plus L G M J,minus L G M J),signed hL hG h,fun z hz => ?_⟩
    exact Prod.ext (hz.unique hL).1 (hz.unique hL).2
  · rintro ⟨z,h,_⟩
    have k := sq_nonneg (z.1-|z.2|)
    rw [h.gap hL hG,mul_nonneg_iff_of_pos_left (by positivity)] at k
    exact sub_nonneg.mp k

theorem Radii.extreme (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    |q| = p ↔ |J| = M*L := by
  rw [eq_comm,← sub_eq_zero,← sq_eq_zero_iff,h.gap hL hG,
    mul_eq_zero, or_iff_right (by positivity),sub_eq_zero,eq_comm]

theorem Radii.massless (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    p = 0 ↔ M = 0 ∧ J = 0 := by
  constructor
  · intro hp
    have hq : q = 0 := abs_nonpos_iff.mp (hp ▸ h.order)
    simpa [hp,hq,BTZ.mass,BTZ.spin,eq_comm] using h.charges hL hG
  · rintro ⟨e,_⟩
    have f := h.mass
    rw [e] at f
    nlinarith [sq_nonneg q]

end
end Theory.BTZQuotient
