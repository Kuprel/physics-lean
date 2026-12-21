import math.SymmetricMomentsReadings

/-!
# The upper edge of the ratio region

Writing the test as y < x ≤ ceiling a b y isolates a single function
of y. It rises continuously to one.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}

theorem one_lt_sqrt : 1 < √x ↔ 1 < x := by
  rw [Real.lt_sqrt zero_le_one,one_pow]

def radius (b y : ℝ) := arcosh (√(1/y)) / b
def ceiling (a b y : ℝ) := y*cosh (a*radius b y)^2

theorem radius_pos (p : 0 < b) (h : 0 < y) (k : y < 1) : 0 < radius b y := by
  have l : 1 < 1/y := (one_lt_div h).mpr k
  exact div_pos (arcosh_pos (one_lt_sqrt.mpr l)) p

theorem radius_nonneg (p : 0 < b) (h : 0 < y) (k : y ≤ 1) : 0 ≤ radius b y :=
  div_nonneg (arcosh_nonneg (one_le_sqrt.mpr ((one_le_div h).mpr k))) p.le

theorem radius_eq (p : 0 < b) (h : 0 < y) (k : y ≤ 1) :
    cosh (b*radius b y) = √(1/y) := by
  rw [radius,mul_div_cancel₀ _ p.ne',cosh_arcosh (one_le_sqrt.mpr ((one_le_div h).mpr k))]

theorem ceiling_gt (p : 0 < a) (q : 0 < b) (h : 0 < y) (k : y < 1) : y < ceiling a b y := by
  have u := one_lt_cosh.mpr (mul_pos p (radius_pos q h k)).ne'
  exact lt_mul_of_one_lt_right h (one_lt_pow₀ u (by decide))

theorem ceiling_lt (p : 0 < a) (q : a < b) (h : 0 < y) (k : y < 1) : ceiling a b y < 1 := by
  have z := radius_pos (p.trans q) h k
  have v : cosh (a*radius b y) < cosh (b*radius b y) := by
    rw [cosh_lt_cosh,abs_of_pos (mul_pos p z),abs_of_pos (mul_pos (p.trans q) z)]
    exact mul_lt_mul_of_pos_right q z
  rw [radius_eq (p.trans q) h k.le] at v
  have d := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ v (cosh_pos _).le (by decide : (2:ℕ) ≠ 0)) h
  rwa [sq_sqrt (by positivity),mul_one_div_cancel h.ne'] at d

theorem edge (p : 0 < a) (q : a < b) (h : 0 < y) (k : y ≤ 1) (w : y < x) :
    boundary a b (√(x/y)) ≤ √(1/y) ↔ x ≤ ceiling a b y := by
  have pb := p.trans q
  have l : 1 < √(x/y) := one_lt_sqrt.mpr ((one_lt_div h).mpr w)
  have t : 0 < arcosh (√(x/y))/a := div_pos (arcosh_pos l) p
  have s := radius_nonneg pb h k
  have e : cosh (a*(arcosh (√(x/y))/a)) = √(x/y) := by
    rw [mul_div_cancel₀ _ p.ne',cosh_arcosh l.le]
  have d : √(x/y) ≤ cosh (a*radius b y) ↔ x ≤ ceiling a b y := by
    rw [sqrt_le_iff,div_le_iff₀ h,mul_comm _ y,ceiling,and_iff_right (cosh_pos _).le]
  rw [← d]
  conv_rhs => lhs; rw [← e]
  conv_lhs => rhs; rw [← radius_eq pb h k]
  unfold boundary
  rw [cosh_le_cosh,abs_of_pos (mul_pos pb t),abs_of_nonneg (mul_nonneg pb.le s),
    mul_le_mul_iff_right₀ pb,cosh_le_cosh,abs_of_pos (mul_pos p t),
    abs_of_nonneg (mul_nonneg p.le s),mul_le_mul_iff_right₀ p]

theorem exact_edge (p : 0 < a) (q : a < b) (_d : 0 < x) (h : 0 < y) :
    accepts a b x y ↔ (x = 1 ∧ y = 1) ∨ (y < 1 ∧ y < x ∧ x ≤ ceiling a b y) := by
  have l : √(x/y) = 1 ↔ x = y := by rw [sqrt_eq_one,div_eq_one_iff_eq h.ne']
  have r : √(1/y) = 1 ↔ y = 1 := by rw [sqrt_eq_one,div_eq_one_iff_eq h.ne',eq_comm]
  have u : 1 < √(x/y) ↔ y < x := by rw [one_lt_sqrt,one_lt_div h]
  rw [accepts,allowed,l,r,u]
  constructor
  · rintro (⟨e,f⟩|⟨e,f⟩)
    · exact Or.inl ⟨e.trans f,f⟩
    have v := (u.mpr e).trans_le ((boundary_gt p q (u.mpr e)).le.trans f)
    have k : y < 1 := (one_lt_div h).mp (one_lt_sqrt.mp v)
    exact Or.inr ⟨k,e,(edge p q h k.le e).mp f⟩
  rintro (⟨e,f⟩|⟨k,e,f⟩)
  · exact Or.inl ⟨e.trans f.symm,f⟩
  exact Or.inr ⟨e,(edge p q h k.le e).mpr f⟩

end
end Theory.SymmetricMoments
