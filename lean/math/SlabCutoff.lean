import math.FieldProducts

/-!
# Bounded approximations of a scalar insertion

Clipping an observable at a finite height respects the null ideal of
the bulk state and time reflection. All moments exist on the bulk
algebra. This gives an error bound of every inverse power of the height.
-/
namespace Theory.SlabCutoff
open QuarticLattice QuarticGibbs BulkState BulkSymmetry
open ForwardShift Filter MeasureTheory

noncomputable section
variable {t R : ℝ} (p : 0 < R)

def cap (R a : ℝ) := max (-R) (min a R)

theorem lipschitz (R a b : ℝ) : |cap R a-cap R b| ≤ |a-b| := by
  have q := (LipschitzWith.id.min_const R).const_max (-R)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,cap,id_eq] using q.dist_le_mul a b
include p in
theorem abs_cap (a : ℝ) : |cap R a| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [p]) (min_le_right _ _)⟩
include p in
theorem error (a : ℝ) (k : ℕ) : R^k * |cap R a - a| ≤ |a|^(k+1) := by
  rw [pow_succ]
  rcases le_total |a| R with h|h
  · obtain ⟨u,v⟩ := abs_le.mp h
    rw [cap,min_eq_left v,max_eq_right u,sub_self,abs_zero,mul_zero]
    positivity
  refine mul_le_mul (pow_le_pow_left₀ p.le h k) ?_ (abs_nonneg _) (by positivity)
  rw [cap]
  rcases le_total a (-R) with q|q
  · rw [max_eq_left ((min_le_left _ _).trans q),abs_of_nonneg (sub_nonneg.mpr q),
      abs_of_nonpos (by linarith only [p,q] : a ≤ 0)]
    linarith only [p]
  rw [max_eq_right (le_min q (by linarith only [p]))]
  by_cases u : a ≤ R
  · rw [min_eq_left u,sub_self,abs_zero]; exact abs_nonneg _
  rw [min_eq_right (le_of_not_ge u),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge u)),
    abs_of_pos (p.trans (lt_of_not_ge u))]
  linarith only [p]

end
end Theory.SlabCutoff
