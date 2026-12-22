import math.SpinParticle
import physics.SpinWeights

/-!
# Particle wavefunctions for integer and half-integer spin

For every n ≥ 0 take the (n+1)-state irreducible spin n/2 at rest and
induce it on the full massive shell. For zero mass use the one-dimensional
characters indexed by signed integers. In both families a full spatial
turn acts on the whole wavefunction by a sign, at every momentum.
-/

namespace Theory.SpinParticle
open SpinFrame SpinPoincare SpinLittle SpinPower SpinWave Wigner Matrix
noncomputable section

variable {m : ℝ} (hm : 0 < m)

/-- The spin labels recovered at rest form exactly one irreducible multiplet. -/
theorem rest_multiplet (n : ℕ) :
    Module.finrank ℂ (space n) = n+1 ∧
    ∀ S : Submodule ℂ (space n),
      (∀ h : Massive hm, ∀ v ∈ S, massive hm n ⟨0,h.1⟩ (fun _ => v) (rest hm) ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
  refine ⟨states n,fun S h => SpinWeights.irreducible hm S ?_⟩
  intro g v hv
  simpa only [at_rest] using h g v hv

end
end Theory.SpinParticle
