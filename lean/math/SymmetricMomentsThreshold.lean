import math.SymmetricMomentsDistortion

/-!
# The threshold for data obeying the log-convexity bound
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b s γ A B t x y : ℝ}

theorem direct_curve (p : 0 < s) (u : 0 < A) (v : 0 < B) (a b : ℝ) :
    s*(A^2/B^2) ≤ ceiling a b (1/B^2/s) ↔
      s*A ≤ cosh (a/b*arcosh (√s*B)) := by
  have e : √(1/(1/B^2/s)) = √s*B := by
    rw [show 1/(1/B^2/s) = s*B^2 by field_simp,Real.sqrt_mul p.le,sqrt_sq v.le]
  rw [ceiling,radius,e,← mul_div_assoc,div_mul_eq_mul_div,
    ← sq_le_sq₀ (mul_pos p u).le (cosh_pos _).le]
  field_simp

theorem scaled (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (u : 1 ≤ A) (v : A ≤ B) (z : 1 < A ∨ s < 1) :
    nearby a b s (A^2/B^2) (1/B^2) ↔
      √s*B ≤ 1 ∨ s*A ≤ cosh (a/b*arcosh (√s*B)) := by
  have i := zero_lt_one.trans_le u
  have j := i.trans_le v
  have m : 1/B^2 ≤ A^2/B^2 := div_le_div_of_nonneg_right (one_le_pow₀ u) (by positivity)
  have n : A^2/B^2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ i.le v 2)
  have d : 1/B^2 < A^2/B^2 ∨ s < 1 :=
    z.imp_left fun k => div_lt_div_of_pos_right (one_lt_pow₀ k (by decide)) (by positivity)
  rw [nearby_iff p q l h (by positivity) m n d,direct_curve l i j,le_div_iff₀ (sq_pos_of_pos j)]
  have e : √s*B ≤ 1 ↔ s*B^2 ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one,mul_pow,sq_sqrt l.le,one_pow]
  rw [e]

theorem compatible_above (p : 0 < a) (q : a < b) (l : 0 < s) (h : s < 1)
    (u : 1 ≤ A) (v : A ≤ B) (z : A ≤ B^(a/b)) (k : s ≤ cutoff (a/b) s) :
    nearby a b s (A^2/B^2) (1/B^2) := by
  rw [scaled p q l h.le u v (Or.inr h)]
  rcases le_total (√s*B) 1 with y|y
  · exact Or.inl y
  have i := p.trans q
  have j := (zero_lt_one.trans_le u).trans_le v
  exact Or.inr ((mul_le_mul k z (zero_le_one.trans u) (l.le.trans k)).trans
    (cutoff_bounds (div_pos p i) ((div_lt_one i).mpr q) j y).1)

theorem rejected_below (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (u : 1 < A) (v : A ≤ B) (z : cutoff (a/b) s * B^(a/b) + 1/2 < s*A)
    (t : 1 < √s*B) :
    ¬nearby a b s (A^2/B^2) (1/B^2) := by
  rw [scaled p q l h u.le v (Or.inl u)]
  have i := p.trans q
  have j := (zero_lt_one.trans u).trans_le v
  exact fun r => z.not_ge ((r.resolve_left t.not_ge).trans
    (cutoff_bounds (div_pos p i) ((div_lt_one i).mpr q) j t.le).2)

end
end Theory.SymmetricMoments
