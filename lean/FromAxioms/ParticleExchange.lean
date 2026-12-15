import FromAxioms.AllParticles
import FromAxioms.SpinContinuation

/-!
# From particle labels to field statistics

Transport the central turn from all three Wigner models to an arbitrary
eligible action. For finite spin or helicity, identify that actual turn
with the exchange factor of a local field satisfying the two-point tests.
The turn is computed also for continuous spin, without assuming such a
point-local field exists for it.
-/
namespace FromAxioms.ParticleExchange
open MeasureTheory SpinFrame SpinPoincare SpinParticle SpinLittle Wigner
open SpinContinuation AllParticles ContinuousSpin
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

def LocalTest (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (W V : ℂ → ℂ) (a b : ℝ), Orbit n W ∧ Orbit n V ∧
    0 < a+b ∧ W middle = a ∧ V middle = b ∧ (ε = 1 ∨ ε = -1) ∧
    W 0 = (ε : ℂ) * V endPoint

/-- A full rotation of the actual representation multiplies every vector
by the sign found from locality. The sign is independent of the field used. -/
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
end FromAxioms.ParticleExchange
