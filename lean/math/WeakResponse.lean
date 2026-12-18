import math.WeakClassification
import math.WeakLimit
import math.SpinTwoSpectrum

/-!
# The two-derivative approximation before imposing reciprocity

The two coefficients are measurements of the second derivative of the
original symbol. The error bound is absolute, so it holds even when the
quadratic part vanishes on a particular mode. Excluding a symbol whose
whole quadratic part vanishes needs a separate nondegeneracy argument.
-/
namespace Theory.WeakField
noncomputable section
open Matrix Forces VariationalResponse

def traceCoeff (K : Symbol) := transverse (second K)
def shearCoeff (K : Symbol) := longitudinal (second K) + traceCoeff K
def leading (K : Symbol) := family (shearCoeff K) (traceCoeff K)

theorem leading_eq (K : Symbol) (k : Vec) (h : Field) :
    let a := shearCoeff K
    let c := traceCoeff K
    leading K k h = candidate a (-a) c (-c) a k h := rfl

theorem leading_scale (K : Symbol) (t : ℝ) (k : Vec) (h : Field) :
    leading K (t • k) h = t^2 • leading K k h :=
  funext fun i => funext fun j =>
    PremiseLinks.candidate_two_derivatives _ _ _ _ _ t k h i j

variable {K : Symbol} {h : Field} {C R : ℝ}

theorem Regular.leading_term (H : Regular K) (k : Vec) (hh : Sym h) :
    second K k h = leading K k h := classify H.quadratic k hh

/-- A bound valid simultaneously on every symmetric field on a ball
where the fourth derivative is controlled. -/
theorem Regular.error (H : Regular K) (hc : Control K R C) {k : Vec} (hk : ‖k‖ ≤ R)
    (hh : Sym h) :
    ‖K k h - leading K k h‖ ≤ C * ‖k‖^4 / 6 * ‖h‖ := by
  have hb := ((K k - (K 0 + second K k)).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (taylor_control hc H.frames.even hk) (norm_nonneg h))
  simpa only [_root_.sub_apply, _root_.add_apply, H.constant hh, zero_add, H.leading_term k hh]
    using hb

theorem Regular.low_energy (H : Regular K) :
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - leading K k h‖ ≤ (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  obtain ⟨r,hR,hc⟩ := control H.smooth
  exact ⟨r,hR,fun _ hk _ hh => H.error hc hk hh⟩

/-- An absolute error at most ε times the two-derivative scale. -/
theorem Regular.tolerance (H : Regular K) (hc : Control K R C) {k : Vec} (hk : ‖k‖ ≤ R)
    {ε : ℝ} (he : C * ‖k‖^2 ≤ 6 * ε) (hh : Sym h) :
    ‖K k h - leading K k h‖ ≤ ε * ‖k‖^2 * ‖h‖ := by
  apply (H.error hc hk hh).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖k‖)]

theorem conserves (K : Symbol) :
    let a := shearCoeff K
    let c := traceCoeff K
    SpinTwoSpectrum.Conserves a (-a) c (-c) a :=
  (conserved_iff _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
end
end Theory.WeakField

namespace Theory.WeakField
noncomputable section
open Matrix Forces VariationalResponse

variable {K : Symbol} {h : Field} {C R : ℝ}

/-- The separate energy condition on observable vacuum modes now selects
the Einstein ratio from the two derived coefficients. -/
theorem Regular.einstein_error (H : Regular K) (hc : Control K R C) {k : Vec} (hk : ‖k‖ ≤ R)
    (hh : Sym h) (hs : SpinTwoSpectrum.Stable (shearCoeff K) (-(shearCoeff K))
      (traceCoeff K) (-(traceCoeff K)) (shearCoeff K)) :
    ‖K k h - (2 * shearCoeff K) • einstein k h‖ ≤ C * ‖k‖^4 / 6 * ‖h‖ := by
  have hr := ((SpinTwoSpectrum.stable_iff (conserves K)).mp hs).2
  have he : leading K k h = (2 * shearCoeff K) • einstein k h :=
    funext fun i => funext fun j =>
      Reciprocity.only_einstein_of_reciprocal (conserves K) hr k h hh i j
  rw [← he]
  exact H.error hc hk hh
end
end Theory.WeakField
