import math.ExpansionReadings
import math.EnergyTests
import math.IntensityAction

namespace Theory
noncomputable section
open Set

variable {ι : Type*}

namespace ExpansionReadings

theorem convergent_local_expansion {a : ι → ℂ} (lab : BoundedMasks a) :
    Summable fun i => ‖a i‖ := by
  exact bounded_masks_iff.mp lab

theorem rescaled {a : ι → ℂ} (lab : BoundedMasks a) (d k : ι → ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      Summable (fun i => ‖(t ^ d i * u ^ k i) • a i‖) :=
  (EnergyTests.expansion a d k).mpr (convergent_local_expansion lab)

open ActionBasis ActionSeries Charges

/-- Feed the measured bound directly into the estimate for the
five leading sectors. No convergence input remains. -/
theorem leading {M : Type*} [AddCommGroup M] [Module ℂ M]
    {n : ℕ} {q r : ℝ} (P : Word → M) (hn : 0 < n)
    (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (symm : ActionSeries.symmetric P q r) (eval : Word → M → ℂ)
    (h : IntensityAction.Evaluation P eval)
    (lab : BoundedMasks fun w => eval w (P w))
    {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ :=
  IntensityAction.leading P hn A B h₀ h₁ symm eval h (convergent_local_expansion lab) ht hs
end ExpansionReadings
end
end Theory
