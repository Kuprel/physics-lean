import physics.Axioms
import math.ClockInterference

/-!
# Applying frame comparisons and clock measurability to a Hilbert space

The labels are arbitrary bijections before calibration. One stationary
two-time comparison supplies the inner products and interval law.
One specified scalar clock reading supplies continuity.
-/
namespace Theory.HilbertClocks
open Axioms Set PartOnePremises
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {D : ℝ → Equiv.Perm E}

theorem stationary (h : A22 (overlapReadout D)) : Stationary D :=
  overlap_iff.mp h

theorem preserves_inner (h : A22 (overlapReadout D)) (t : ℝ) (x y : E) :
    ⟪reset D t x,reset D t y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (stationary h).inner t x y

theorem compares_intervals (h : A22 (overlapReadout D)) (a b s : ℝ) (x y : E) :
    dist (move D (a+s) (b+s) x) y = dist (move D a b x) y :=
  congrArg (dist · y) ((stationary h).translate a b s x)

variable [SecondCountableTopology E]

theorem readings_iff :
    A22 (overlapReadout D) ∧ A25 (clockReadout D) ↔ Conditions (reset D) :=
  (and_congr_left' overlap_iff).trans clock_iff

theorem of_readings (overlaps : A22 (overlapReadout D)) (clock : A25 (clockReadout D)) :
    Conditions (reset D) :=
  readings_iff.mp ⟨overlaps,clock⟩

theorem generator_of_readings [CompleteSpace E] (overlaps : A22 (overlapReadout D))
    (clock : A25 (clockReadout D)) :
    ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
      (∀ x : H.domain, ∀ t, HasDerivAt (fun s => move D 0 s x.val)
        (-Complex.I • move D 0 t (H x)) t) ∧
      ∀ x t, x ∈ H.domain ↔ DifferentiableAt ℝ (fun s => move D 0 s x) t :=
  generator_of_kernel (stationary overlaps) clock

end
end Theory.HilbertClocks
