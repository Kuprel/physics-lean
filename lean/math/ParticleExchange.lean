import math.AllParticles
import math.Links

/-!
# From particle labels to field statistics

Transport the central turn from all three Wigner models to an arbitrary
eligible action. For finite spin or helicity, `physics.ParticleExchange` identifies that actual turn with the
exchange factor of a local field satisfying the two-point tests, whose boost weight is assumed to match the label.
The turn is computed also for continuous spin, without assuming such a
point-local field exists for it.
-/
namespace Theory.ParticleExchange
open MeasureTheory SpinFrame SpinPoincare SpinParticle SpinLittle Wigner
open AllParticles ContinuousSpin
noncomputable section

def index : Label → ℕ
  | .massive _ _ n => n
  | .helicity n => n.natAbs
  | .continuousSpin _ _ s => if s then 1 else 0

def ordinary : Label → Prop
  | .continuousSpin .. => False
  | _ => True

theorem central_move : (⟨-1,central lightRay⟩ : Light) = move 0 0 (2 * Real.pi) := by
  have hs : SpinLift.shear 0 0 = 1 := by
    apply mat_injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,SpinLift.shear]
  apply Subtype.ext
  change -1 = SpinLift.shear 0 0 * SpinLift.rot (2*Real.pi)
  rw [hs,SpinLift.rot_two_pi,one_mul]

local instance : MeasurableSpace Fiber := borel _
local instance : BorelSpace Fiber := ⟨rfl⟩

theorem continuous_turn (r : ℝ) (s : Bool) (ψ : Space) :
    (model r s).U fullTurn ψ = (if s then (-1 : ℂ) else 1) • ψ := by
  apply Lp.ext
  refine ((ContinuousSpin.induced r s).apply_ae fullTurn ψ).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ ψ).symm
  refine Filter.Eventually.of_forall fun p => ?_
  change SpinWave.particle lightRay SpinOrbit.massless (D r s) fullTurn ψ p = _
  rw [turn_action,central_move,sheet]
  rfl

private theorem parity (z : ℤ) : (-1 : ℂ)^(-z) = (-1 : ℂ)^z.natAbs := by
  cases z with
  | ofNat n => simp [← inv_pow]
  | negSucc n =>
    change (-1 : ℂ) ^ (↑(n+1) : ℤ) = (-1 : ℂ) ^ (n+1)
    rw [zpow_natCast]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H}

theorem turn {l : Label} (e : Represents U l) (x : H) :
    U fullTurn x = ((-1 : ℂ)^index l) • x := by
  cases l with
  | massive m h n =>
    obtain ⟨T,hT⟩ := e
    apply T.injective
    rw [hT,map_smul]
    exact ParticleHilbert.massive_turn h n _
  | helicity n =>
    obtain ⟨T,hT⟩ := e
    apply T.injective
    rw [hT,map_smul]
    exact (ParticleHilbert.light_turn n _).trans (by rw [parity]; rfl)
  | continuousSpin r hr s =>
    obtain ⟨T,hT⟩ := e
    apply T.injective
    rw [hT,map_smul]
    exact (continuous_turn r s _).trans (by cases s <;> simp [index])

end
end Theory.ParticleExchange
