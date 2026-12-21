import math.SymmetricMomentsRectangle

/-!
# How much independent multiplicative uncertainty an obstruction can survive

The factor s is (1−δ)/(1+δ) when the four original readings
are given with independent relative errors δ.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b s γ A B t x y : ℝ}

def cutoff (γ s : ℝ) := ((2:ℝ)^γ/2)*(√s)^γ

theorem cosh_bounds (p : 0 < γ) (q : γ < 1) (h : 1 ≤ x) :
    (2:ℝ)^γ/2*x^γ ≤ cosh (γ*arcosh x) ∧
      cosh (γ*arcosh x) ≤ (2:ℝ)^γ/2*x^γ + 1/2 := by
  let t := arcosh x
  have u : 0 ≤ t := Real.arcosh_nonneg h
  have v : 2*x = exp t + exp (-t) := by
    have e : cosh t = x := Real.cosh_arcosh h
    rw [cosh_eq] at e
    linarith only [e]
  have e : (2:ℝ)^γ/2*x^γ = (exp t + exp (-t))^γ/2 := by
    rw [← v,mul_rpow (by norm_num) (zero_le_one.trans h)]
    ring
  rw [e,cosh_eq,mul_comm γ,← neg_mul,Real.exp_mul,Real.exp_mul]
  constructor
  · exact div_le_div_of_nonneg_right
      (Real.rpow_add_le_add_rpow (exp_pos _).le (exp_pos _).le p.le q.le) (by norm_num)
  have k := Real.rpow_le_rpow (exp_pos t).le (le_add_of_nonneg_right (exp_pos (-t)).le) p.le
  have z := Real.rpow_le_one (exp_pos (-t)).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u)) p.le
  change (exp t^γ+exp (-t)^γ)/2 ≤ _
  linarith only [k,z]

theorem cutoff_bounds (p : 0 < γ) (q : γ < 1) (u : 0 < B) (h : 1 ≤ √s*B) :
    cutoff γ s*B^γ ≤ cosh (γ*arcosh (√s*B)) ∧
    cosh (γ*arcosh (√s*B)) ≤ cutoff γ s*B^γ + 1/2 := by
  have e := cosh_bounds p q h
  rw [mul_rpow (sqrt_nonneg s) u.le,← mul_assoc] at e
  exact e

def nearby (a b s x y : ℝ) :=
  ∃ z ∈ Icc (s*x) (x/s), ∃ w ∈ Icc (s*y) (y/s), accepts a b z w

theorem span (l : 0 < s) (h : s ≤ 1) (p : 0 < x) : s*x ≤ x/s :=
  (mul_le_of_le_one_left p.le h).trans (le_div_self p.le l h)

theorem nearby_iff (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (t : 0 < y) (u : y ≤ x) (v : x ≤ 1) (z : y < x ∨ s < 1) :
    nearby a b s x y ↔ s ≤ y ∨ s*x ≤ ceiling a b (y/s) := by
  have d := t.trans_le u
  let I : Band := ⟨s*x,x/s,mul_pos l d,span l h d⟩
  let J : Band := ⟨s*y,y/s,mul_pos l t,span l h t⟩
  change (∃ z ∈ I.carrier, ∃ w ∈ J.carrier, accepts a b z w) ↔ _
  rw [rectangle p q]
  change ((s*x ≤ 1 ∧ 1 ≤ x/s) ∧ (s*y ≤ 1 ∧ 1 ≤ y/s) ∨
    s*x < 1 ∧ s*y < 1 ∧ s*y < x/s ∧ s*x ≤ ceiling a b (min (y/s) 1)) ↔ _
  rw [one_le_div l,one_le_div l]
  rcases le_or_gt s y with j|j
  · exact iff_of_true (Or.inl ⟨⟨mul_le_one₀ h d.le v,j.trans u⟩,
      ⟨mul_le_one₀ h t.le (u.trans v),j⟩⟩) (Or.inl j)
  have k : s*y < x/s := by
    apply lt_of_lt_of_le _ (le_div_self d.le l h)
    rcases z with z|z
    · exact (mul_le_of_le_one_left t.le h).trans_lt z
    exact (mul_lt_of_lt_one_left t z).trans_le u
  rw [min_eq_left ((div_lt_one l).mpr j).le]
  constructor
  · rintro (m|m)
    · exact Or.inl m.2.2
    exact Or.inr m.2.2.2
  rintro (e|e)
  · exact (j.not_ge e).elim
  have i := e.trans_lt (ceiling_lt p q (div_pos t l) ((div_lt_one l).mpr j))
  exact Or.inr ⟨i,(mul_le_mul_of_nonneg_left u l.le).trans_lt i,k,e⟩

end
end Theory.SymmetricMoments
