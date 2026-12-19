import math.WindowEnergy
import math.SectorLabels

/-!
# The observer energy floor from repeatable preparations

A single reading does not fix the position of the vacuum in a bounded
spectrum. Use preparations of unbounded multiplicity in one generator.
The one-sided error may grow in total, with arbitrarily small excess
per copy. No vacuum eigenvector or common lower bound on different
generators is required.
-/
namespace Theory
noncomputable section
open Set MeasureTheory PremiseLinks

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}
  {prepared : ℝ → ℕ → ℝ → Prop} {samples : Set ℝ}

namespace ObserverReadings

section Windows
open LorentzSpectrum ObserverSpectrum

def windows (μ : Measure Four) : Set ℝ :=
  {x | ∃ t v a b : ℝ, 0 < t ∧ v^2 + a^2 + b^2 < t^2 ∧
    ∃ K : Set Four, IsCompact K ∧ x = ∫ p in K, observed t v a b p ∂μ}
end Windows

/-! ## One observer suffices

A nonnegative floor for the energy readings along a single future
worldline already puts the joint spectrum in the forward cone. The action
of the spinor frames moves the momentum law, and a boost carries the rest
observer to any other future observer. -/

section OneObserver
open SpinFrame SpinPoincare Matrix ParticleEnergy
open scoped InnerProductSpace

/-- Spinor frames preserve the Minkowski pairing. -/
theorem pairing_move (A : Spinor) (q w : Four) :
    SharpMass.move A q ⬝ᵥ (Gauge.metric *ᵥ SharpMass.move A w) = q ⬝ᵥ (Gauge.metric *ᵥ w) := by
  rw [SharpMass.move_apply,SharpMass.move_apply,← vecMul_transpose,← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec,(SpinFrame.frame A).eq]

theorem energy_move (A : Spinor) (q w : Four) :
    FutureSpectrum.energy (SharpMass.move A w) (SharpMass.move A q) =
      FutureSpectrum.energy w q := by
  change -(SharpMass.move A q ⬝ᵥ (Gauge.metric *ᵥ SharpMass.move A w)) =
    -(q ⬝ᵥ (Gauge.metric *ᵥ w))
  rw [pairing_move]

/-- A spinor frame carries the rest observer to any future observer, up
to a positive scale of the energy. -/
theorem observer_boost {v : Four} (hv : FutureSpectrum.Observer v) :
    ∃ A : Spinor, ∃ m : ℝ, 0 < m ∧
      ∀ q, FutureSpectrum.energy v (SharpMass.move A q) = m * q 0 := by
  have hm : 0 < Real.sqrt (-Wigner.interval v) := Real.sqrt_pos.mpr (neg_pos.mpr hv.2)
  obtain ⟨A,hA⟩ := SpinOrbit.massive hm
    ⟨v,by rw [Real.sq_sqrt (neg_nonneg.mpr hv.2.le),neg_neg],hv.1⟩
  have e : SharpMass.move A (Wigner.rest hm).momentum = v := by
    rw [SharpMass.move_apply,← SpinOrbit.momentum,hA]
  refine ⟨A,_,hm,fun q => ?_⟩
  calc FutureSpectrum.energy v (SharpMass.move A q)
      = FutureSpectrum.energy (SharpMass.move A (Wigner.rest hm).momentum)
          (SharpMass.move A q) := by rw [e]
    _ = FutureSpectrum.energy (Wigner.rest hm).momentum q := energy_move A q _
    _ = _ := by
      rw [FutureSpectrum.eval]
      simp [Wigner.rest,FutureSpectrum.spatial,mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

/-- The normalized energy readings of a single observer. -/
def readingsAt (v : Four) : Set ℝ :=
  {r | ∃ x : (Stone.generator (worldline U h v)).domain,
    x.val ≠ 0 ∧ r = (⟪x.val, Stone.generator (worldline U h v) x⟫_ℂ).re / ‖x.val‖ ^ 2}

theorem readingsAt_subset {v : Four} (hv : FutureSpectrum.Observer v) :
    readingsAt U h v ⊆ ObserverParticles.readings U h :=
  fun _ ⟨x,hx,e⟩ => ⟨v,hv,x,hx,e⟩

theorem floor_at (v : Four) :
    EnergyFloor (readingsAt U h v) 0 ↔
      SpectralEnergy.Positive (translations U h) (FutureSpectrum.energy v) := by
  change _ ↔ ∀ x : (Stone.generator (worldline U h v)).domain,
    0 ≤ (⟪x.val, Stone.generator (worldline U h v) x⟫_ℂ).re
  constructor
  · intro floor x
    by_cases hx : x.val = 0
    · simp [hx]
    have pos : 0 < ‖x.val‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    simpa only [zero_mul] using (le_div_iff₀ pos).mp (floor _ ⟨x,hx,rfl⟩)
  · rintro pos _ ⟨x,_,rfl⟩
    exact div_nonneg (pos x) (sq_nonneg _)

variable [CompleteSpace E]

/-- The momentum law of a transformed vector is the transformed law. -/
theorem law_move (g : Lifted) (x : E) :
    JointMomentum.law (translations U h) (U g x) =
      (JointMomentum.law (translations U h) x).map (SharpMass.move g.linear) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [JointMomentum.characteristic,charFunDual_apply,integral_map
    (SharpMass.move g.linear).continuous.measurable.aemeasurable
    (show Continuous fun p => Complex.exp (↑(L p) * Complex.I) by fun_prop).aestronglyMeasurable]
  change inner ℂ (U g x)
      (U (MomentumSpectrum.translate (MomentumSpectrum.displacement L)) (U g x)) =
    charFunDual (JointMomentum.law (translations U h) x) (L.comp (SharpMass.move g.linear))
  rw [JointMomentum.characteristic,← (U g).inner_map_map x]
  congr 1
  have eq := congrArg (fun k => U k x) (SharpMass.commute g L).symm
  simp only [map_mul] at eq
  exact eq

theorem law_turn (A : Spinor) (x : E) :
    JointMomentum.law (translations U h) (U ⟨0,A⟩ x) =
      (JointMomentum.law (translations U h) x).map (SharpMass.move A) :=
  law_move U h ⟨0,A⟩ x

/-- Nonnegative energy for one future observer gives nonnegative rest energy. -/
theorem rest_of_observer {v : Four} (hv : FutureSpectrum.Observer v)
    (pos : ∀ x, ∀ᵐ p ∂JointMomentum.law (translations U h) x, 0 ≤ FutureSpectrum.energy v p)
    (x : E) : ∀ᵐ q ∂JointMomentum.law (translations U h) x, 0 ≤ q 0 := by
  obtain ⟨A,m,hm,e⟩ := observer_boost hv
  have moved := pos (U ⟨0,A⟩ x)
  rw [law_turn U h A x] at moved
  filter_upwards [(ae_map_iff (SharpMass.move A).continuous.measurable.aemeasurable
    (isClosed_le continuous_const (FutureSpectrum.energy v).continuous).measurableSet).mp moved]
    with q hq
  have scaled : 0 ≤ FutureSpectrum.energy v (SharpMass.move A q) := hq
  rw [e] at scaled
  exact nonneg_of_mul_nonneg_right scaled hm

/-- Nonnegative rest energy gives nonnegative energy for every future observer. -/
theorem observer_of_rest (rest : ∀ x, ∀ᵐ q ∂JointMomentum.law (translations U h) x, 0 ≤ q 0)
    {v : Four} (hv : FutureSpectrum.Observer v) (x : E) :
    ∀ᵐ p ∂JointMomentum.law (translations U h) x, 0 ≤ FutureSpectrum.energy v p := by
  obtain ⟨A,m,hm,e⟩ := observer_boost hv
  have back : U ⟨0,A⟩ (U (⟨0,A⟩ : Lifted)⁻¹ x) = x := by
    have one := congrArg (fun k => U k x) (mul_inv_cancel (⟨0,A⟩ : Lifted))
    simp only [map_mul,map_one] at one
    exact one
  rw [← back,law_turn U h A]
  apply (ae_map_iff (SharpMass.move A).continuous.measurable.aemeasurable
    (isClosed_le continuous_const (FutureSpectrum.energy v).continuous).measurableSet).mpr
  filter_upwards [rest (U (⟨0,A⟩ : Lifted)⁻¹ x)] with q hq
  show 0 ≤ FutureSpectrum.energy v (SharpMass.move A q)
  rw [e]
  exact mul_nonneg hm.le hq

/-- Nonnegative energy for a single future observer already gives the
forward cone. Lorentz covariance moves the floor to every observer. -/
theorem single_observer {v : Four} (hv : FutureSpectrum.Observer v) :
    SpectralEnergy.Positive (translations U h) (FutureSpectrum.energy v) ↔
      ∀ x, (JointMomentum.law (translations U h) x).support ⊆ FutureSpectrum.cone := by
  rw [FutureSpectrum.support_iff,SpectralEnergy.halfspace]
  constructor
  · intro pos w hw
    exact (SpectralEnergy.halfspace _ _).mpr
      (observer_of_rest U h (rest_of_observer U h hv pos) hw)
  · intro all
    exact (SpectralEnergy.halfspace _ _).mp (all v hv)

end OneObserver
end ObserverReadings
end
end Theory
