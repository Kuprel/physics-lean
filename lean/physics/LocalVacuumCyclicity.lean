import math.LocalVacuumCyclicity
import math.StationaryVacuum
import physics.SampleBounds

namespace Theory.LocalVacuumCyclicity
noncomputable section
open MeasureTheory TranslationSpectrum

variable {P H B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
  [SecondCountableTopology P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each observer repeats readings in the actual spectral support. -/
theorem spectrum_of_repeatability (D : Data P H) (direction : B → StrongDual ℝ P)
    {G : Type*} {s : G → Set ℝ} {vac : B → ℝ} {prep : B → ℝ → ℕ → ℝ → Prop}
    (floor : Axioms.A26 s)
    (copies : ∀ b, Axioms.A27 s (vac b) (D.readings (direction b)) (prep b)) :
    Spectrum D direction := by
  intro b x
  exact (D.ae_readings (direction b) x).mono fun _ h => (copies b).samples_nonnegative floor _ h

end
end Theory.LocalVacuumCyclicity
