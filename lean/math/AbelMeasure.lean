import math.AbelBound

/-!
# A positive measure from the spatial integral

Normalize the last integral by t/π. Its representing measure is
supported on nonnegative parameters and has finite Laplace
integrals at every positive time.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open LaplaceTests

def reading (F : ℝ → ℝ) (t : ℝ) := Real.pi⁻¹ * (t * line F t)

variable {F : ℝ → ℝ} (b : triples F) (h : Tendsto F atTop (𝓝 0))
include b h

theorem triples.reading_positive : Positive (reading F) := by
  have c := triples.profile b h
  have w := Lines.integrate (triples.spatial c b)
    (fun t p => continuous_const.mul (c.slice p))
    (fun t p => (triples.finite c b p).const_mul t)
    (fun t _ x => by rw [even])
  apply Positive.congr (Positive.scale (c := Real.pi⁻¹) w (by positivity))
  intro t _
  rw [reading,RadialTrace.line,integral_const_mul]

theorem triples.measure : ∃ μ, Represents (reading F) μ :=
  represent (triples.reading_positive b h)

end
end Theory.RadialTrace
