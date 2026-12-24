import math.ParticleExchange
import physics.AllParticles
import physics.SpinContinuation

/-!
# From particle labels to field statistics

Transport the central turn from all three Wigner models to an arbitrary
eligible action. For finite spin or helicity, identify that actual turn with the exchange factor of a
local field satisfying the two-point tests. Its boost weight is assumed to match the particle label.
The turn is computed also for continuous spin, without assuming such a
point-local field exists for it.
-/
namespace Theory.ParticleExchange
open MeasureTheory SpinFrame SpinPoincare SpinParticle SpinLittle Wigner
open SpinContinuation AllParticles ContinuousSpin
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H}

def LocalTest (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (W V : ℂ → ℂ) (a b : ℝ), Orbit n W ∧ Orbit n V ∧
    0 < a+b ∧ W middle = a ∧ V middle = b ∧ (ε = 1 ∨ ε = -1) ∧
    W 0 = (ε : ℂ) * V endPoint

/-- A full turn multiplies every vector by a sign fixed by the label. For finite spin or helicity, a local field passing
the two-point tests has the same exchange sign if its boost weight matches the label. That match is assumed. -/
theorem classified [CompleteSpace H] (h : SharpMass.Eligible U) :
    ∃! l, Represents U l ∧
      (∀ x, U fullTurn x = ((-1 : ℂ)^index l) • x) ∧
      (ordinary l → ∀ ε, LocalTest (index l) ε →
        ε = (-1 : ℝ)^index l ∧ ∀ x, U fullTurn x = (ε : ℂ) • x) := by
  obtain ⟨l,hl,hu⟩ := (all_particles U).mp h
  refine ⟨l, ⟨hl, turn hl, ?_⟩, fun j hj => hu j hj.1⟩
  rintro _ ε ⟨W,V,a,b,hw,hv,hn,wa,vb,hs,hc⟩
  have he := (statistics hw hv hn wa vb hs hc).1
  refine ⟨he,fun x => ?_⟩
  rw [turn hl, he]
  push_cast
  rfl

end
end Theory.ParticleExchange
