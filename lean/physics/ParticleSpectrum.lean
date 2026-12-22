import math.ParticleSpectrum
import physics.SpinIrrep

/-!
# Positive energy and nontrivial translations

All vector spectral measures are carried by the future mass shell.
The origin has zero weight even in a massless representation. A vector
fixed by translations would have all its weight at the origin.
-/

namespace Theory.ParticleSpectrum
open MeasureTheory Filter Wigner SpinFrame SpinPoincare MomentumSpectrum SpinIrrep
open scoped ENNReal ContinuousSpin
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem massive (hm : 0 < m) (n : ℕ) : Particle (μ := ShellMeasure.massive hm)
    (V := SpinPower.space n) (massiveModel hm n).U :=
  particle (V := SpinPower.space n) (massiveModel hm n).law (ParticleHilbert.massive_strong hm n)
    (massive_irreducible hm n) (ShellPackets.rest_packet hm n)

end
end Theory.ParticleSpectrum
