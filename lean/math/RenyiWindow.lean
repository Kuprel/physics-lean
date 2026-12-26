import math.RenyiProfile

/-!
# Allowed values at a fixed affinity for fully supported pairs

A geometric average of the two directed overlaps has a closed
endpoint given by a hyperbolic cosine. Below order one the opposite
endpoint is open for unequal laws with common support.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

def limitValue (s f : ℝ) := f*cosh (s*arcosh (1/f))

def window (s f v : ℝ) := (f = 1 ∧ v = 1) ∨
  (f < 1 ∧ if s < 1 then f < v ∧ v ≤ limitValue s f else limitValue s f ≤ v)

theorem inner_edge (p : 0 < s) (u : 0 < f) (r : f ≤ 1) (h : f < v) :
  boundary s 1 (v/f) ≤ 1/f ↔ v ≤ limitValue s f := by
  have i := arcosh_pos ((one_lt_div u).mpr h)
  have d := (one_le_div u).mpr r
  have e := arcosh_nonneg d
  have z : 1 < v/f := (one_lt_div u).mpr h
  have c : v/f ≤ cosh (s*arcosh (1/f)) ↔ v ≤ limitValue s f := by
    rw [div_le_iff₀ u,limitValue,mul_comm f]
  rw [← c,boundary,one_mul]
  conv_lhs => rhs; rw [← cosh_arcosh d]
  conv_rhs => lhs; rw [← cosh_arcosh z.le]
  rw [cosh_le_cosh,abs_of_pos (div_pos i p),abs_of_nonneg e,
    div_le_iff₀ p,mul_comm _ s,cosh_le_cosh,abs_of_pos i,abs_of_nonneg (mul_nonneg p.le e)]

theorem inner_iff (p : 0 < s) (q : s < 1) (u : 0 < f) :
    allowed s 1 (v/f) (1/f) ↔ window s f v := by
  rw [window,ite_eq_left q,allowed,div_eq_one_iff_eq u.ne',div_eq_one_iff_eq u.ne',one_lt_div u]
  constructor
  · rintro (⟨e,g⟩|⟨h,d⟩)
    · exact Or.inl ⟨g.symm,e.trans g.symm⟩
    have z := (one_lt_div u).mpr h
    have r := (one_lt_div u).mp (z.trans_le ((boundary_gt p q z).le.trans d))
    exact Or.inr ⟨r,h,(inner_edge p u r.le h).mp d⟩
  rintro (⟨e,g⟩|⟨r,h,d⟩)
  · exact Or.inl ⟨g.trans e.symm,e.symm⟩
  exact Or.inr ⟨h,(inner_edge p u r.le h).mpr d⟩

theorem outer_iff (q : 1 < s) (u : 0 < f) :
    allowed 1 s (1/f) (v/f) ↔ window s f v := by
  rw [window,ite_eq_right q.not_gt,allowed,div_eq_one_iff_eq u.ne',div_eq_one_iff_eq u.ne',
    one_lt_div u,le_div_iff₀ u,boundary,div_one,mul_comm _ f,limitValue]
  constructor
  · rintro (⟨e,g⟩|h)
    · exact Or.inl ⟨e.symm,g.trans e.symm⟩
    exact Or.inr h
  rintro (⟨e,g⟩|h)
  · exact Or.inl ⟨e.symm,g.trans e.symm⟩
  exact Or.inr h

theorem Profile.necessary (D : Profile ι) (p : 0 < s) (q : s ≠ 1) :
    window s D.affinity (D.geom s) := by
  rcases lt_or_gt_of_ne q with h|h
  · apply (inner_iff p h D.affinity_pos).mp
    simpa only [D.geom_one] using D.region p h
  apply (outer_iff h D.affinity_pos).mp
  simpa only [D.geom_one] using D.region one_pos h

end
end Theory.RenyiRange
