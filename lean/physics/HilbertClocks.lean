import physics.Axioms
import math.HilbertClocks

/-!
# Applying frame comparisons and clock measurability to a Hilbert space

The explicit choice of protocols matters. The same overlap quadratures
are compared against the time origin and translated intervals are tested
at the same reference vectors. Resetting the clock needs no new premise.
-/
namespace Theory.HilbertClocks
open Axioms Set PartOnePremises
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {D : ℝ → Equiv.Perm E}

theorem preserves_inner (h : A22 (quadrature D)) (t : ℝ) (x y : E) :
    ⟪reset D t x,reset D t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have a := Real.sigmoid_injective (h t 0 (x,y) true)
  have b := Real.sigmoid_injective (h t 0 (x,y) false)
  apply Complex.ext
  · simpa [move,reset] using a
  · simpa [move,reset] using b

theorem compares_intervals (h : A22 (separation D)) (a b s : ℝ) (x y : E) :
    dist (move D (a+s) (b+s) x) y = dist (move D a b x) y := by
  simpa only [add_zero] using Real.sigmoid_injective (h s 0 (a,b,x) y)

variable [SecondCountableTopology E]

/-- Countability is automatic in this setting, including finite dimensions. -/
theorem of_readings (overlaps : A22 (quadrature D)) (steps : A22 (separation D))
    (clock : ∀ x y, A25 (fun t => dist (move D 0 t x) y)) :
    Conditions (reset D) := by
  refine ⟨preserves_inner overlaps,?_,?_,?_⟩
  · simpa only [move_reset] using (show ∀ a b s x y,
      dist (move D (a+s) (b+s) x) y = dist (move D a b x) y from compares_intervals steps)
  · intro x y
    simp only [move_reset]
    exact clock x y
  · exact fun x => countable_samples (fun t => move (reset D) 0 t x)

theorem generator_of_readings [CompleteSpace E] (overlaps : A22 (quadrature D))
    (steps : A22 (separation D)) (clock : ∀ x y, A25 (fun t => dist (move D 0 t x) y)) :
    ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
      (∀ x : H.domain, ∀ t, HasDerivAt (fun s => move D 0 s x.val)
        (-Complex.I • move D 0 t (H x)) t) ∧
      ∀ x t, x ∈ H.domain ↔ DifferentiableAt ℝ (fun s => move D 0 s x) t := by
  simpa only [move_reset] using generator (of_readings overlaps steps clock)

end
end Theory.HilbertClocks
