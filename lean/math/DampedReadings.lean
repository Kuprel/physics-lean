import math.DampedSlope

/-!
# A mass bound from two energy readings

The corrected log slope uses the original correlation above its
plateau. The later reading may move by an arbitrary positive amount.
Both endpoints move the bound in the same direction.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

variable {s u v : ℝ}

def two (A : Data) (s t : ℝ) := (log (reduced A s) - log (reduced A t))/(t-s)

theorem log_diff (A : Data) (p : 0 < t) :
    HasDerivAt (fun r => log (reduced A r)) (-estimate A t) t := by
  refine ((reduced_diff A p).log (reduced_pos A p).ne').congr_deriv ?_
  have q := A.pos _ p
  have h : 0 < factor t := by unfold factor; positivity
  rw [current,reduced,estimate]
  field_simp

theorem intermediate (A : Data) (p : 0 < s) (h : s < t) :
    ∃ r ∈ Ioo s t, two A s t = estimate A r := by
  obtain ⟨r,u,v⟩ := exists_hasDerivAt_eq_slope _ (fun x => -estimate A x) h
    (fun x b => (log_diff A (p.trans_le b.1)).continuousAt.continuousWithinAt)
    (fun x b => log_diff A (p.trans b.1))
  refine ⟨r,u,?_⟩
  rw [two,← neg_sub,neg_div,← v,neg_neg]

end
end Theory.DampedRadial
