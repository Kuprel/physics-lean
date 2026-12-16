import FromAxioms.PolarizationRates
import FromAxioms.ActionSeries

/-!
# The leading action from measured polarization intensities

Give the intensity example in CheckCitedNodes a name so its physical
premises and its proof dependencies can be read from Lean's index.
-/

namespace FromAxioms.IntensityAction
open ActionBasis ActionSeries Charges

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Zero coefficients contribute nothing. Conjugate Yukawa words give
conjugate values. -/
structure Evaluation (P : Word → M) (eval : Word → M → ℂ) : Prop where
  zero : ∀ w, eval w 0 = 0
  real : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w))

/-- Absolute convergence at the point where the expansion is evaluated. -/
def Converges (P : Word → M) (eval : Word → M → ℂ) : Prop :=
  Summable fun w => ‖eval w (P w)‖

/-- At both probe settings the shifted and unshifted intensities agree
in the limit. The five leading sectors then have a uniform error bound. -/
theorem leading {n : ℕ} {q r : ℝ} (P : Word → M) (hn : 0 < n)
    (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (symm : ActionSeries.symmetric P q r) (eval : Word → M → ℂ)
    (h : Evaluation P eval) (abs : Converges P eval)
    {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ := by
  have charges := PolarizationRates.charges A B hn h₀ h₁
  obtain ⟨g₀,g₁⟩ := (FluxPump.family_iff hn q r).mpr charges.2
  exact (ActionSeries.leading_gravity_matter_action P hn g₀ g₁ symm eval h.zero h.real abs).2 t ht s hs

end FromAxioms.IntensityAction
