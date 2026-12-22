import math.SpinIrrep
import physics.SpinParticle

/-!
# Irreducibility on a momentum shell

Translation coefficients separate momenta. An orthogonal vector to an
invariant subspace must therefore be pointwise orthogonal to every
transport of a nonzero member. Haar transport and continuity give all
the little-group rotations at the chosen pair of momenta.
-/

namespace Theory.SpinIrrep
open MeasureTheory Filter Wigner SpinFrame SpinPoincare SpinOrbit SpinWave SpinPower
open FrameChange HaarOrbit MomentumSpectrum
open scoped InnerProductSpace
noncomputable section

variable {m : ℝ} {k : Shell m} {μ : Measure (Shell m)} {L : Section k}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable (M : Model L μ V)

variable [SecondCountableTopology V]

variable [SFinite μ] [CompleteSpace V]

theorem massive_cyclic (hm : 0 < m) (n : ℕ) :
    Cyclic (V := space n) (massiveModel hm n).D := by
  apply cyclic
  exact SpinWeights.irreducible hm

theorem massive_irreducible (hm : 0 < m) (n : ℕ) :
    Irreducible (μ := ShellMeasure.massive hm) (V := space n) (massiveModel hm n).U :=
  induced_irreducible (V := space n) (massiveModel hm n) (massive_cyclic hm n)

end
end Theory.SpinIrrep
