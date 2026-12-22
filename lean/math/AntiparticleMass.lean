import math.MassiveSpinorField
import math.ShellSeparation

/-!
# Equal masses from the two independent vacuum orderings

Allow the particle and antiparticle spectra to have distinct mass
parameters. The two orderings can be evaluated separately, by switching
off the unused coefficient in each field. The spacelike vacuum locality
test alone forces both masses and both coupling magnitudes to agree.
-/
namespace Theory.AntiparticleMass
noncomputable section
open SpinStatistics PremiseLinks MassiveModes SpectralBoost

variable {m n a b z : ℝ} {κ lam : ℂ}

theorem weight_pos (hw : κ ≠ 0 ∨ lam ≠ 0) : 0 < ‖κ‖^2 ∨ 0 < ‖lam‖^2 := by
  rcases hw with hk|hl
  · left; positivity
  · right; positivity

end
end Theory.AntiparticleMass
