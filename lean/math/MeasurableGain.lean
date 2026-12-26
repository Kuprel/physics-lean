import Mathlib
import math.Irreducible

namespace Theory.MeasurableGain

/-- Additive readouts have the right gain on every real drive if each
one-dimensional scan is measurable. No continuity on the drive space is needed. -/
theorem scale_of_measurable {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℂ)
    (add : ∀ x y, f (x+y) = f x + f y) (scan : ∀ x, Measurable fun t : ℝ => f (t • x))
    (a : ℝ) (x : E) : f (a • x) = a • f x := by
  have zero : f 0 = 0 := by simpa using (add 0 0).symm
  let g : ℝ →+ ℂ :=
    ⟨⟨fun t => f (t • x),by rw [zero_smul,zero]⟩,fun t u => by dsimp only; rw [add_smul,add]⟩
  have c := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable g (scan x)
  have h : f ((a • (1 : ℝ)) • x) = a • f ((1 : ℝ) • x) :=
    (g.toRealLinearMap c).map_smul a 1
  simpa using h

end Theory.MeasurableGain
