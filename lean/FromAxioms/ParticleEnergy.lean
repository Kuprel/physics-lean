import FromAxioms.FutureSpectrum
import FromAxioms.SpinorFrames

/-!
# The spectrum condition for a Poincaré action

Convert the actual spacetime action to the dual parametrization. Its
Stone generators along future observer worldlines now suffice for the
spectral input to the particle classification. This includes the unitary
lift of a strongly continuous projective representation.
-/
namespace FromAxioms.ParticleEnergy

open SpinFrame SpinPoincare MomentumSpectrum Matrix MeasureTheory TranslationAlgebra
open FutureSpectrum SpectralEnergy StrongUnitary
open scoped InnerProductSpace
noncomputable section

theorem continuous_displacement : Continuous displacement := by
  unfold displacement
  exact continuous_const.matrix_mulVec (continuous_pi fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Four)).continuous)

theorem observer_line (v : Four) (t : ℝ) :
    displacement ((-t) • energy v) = t • v := by
  have e : (-t) • energy v = t • SharpMass.paired v := by
    ext p
    change -t * -(SharpMass.paired v p) = t * SharpMass.paired v p
    rw [neg_mul_neg]
  rw [e]
  exact (Matrix.mulVec_smul Gauge.metric t (fun i => SharpMass.paired v (Pi.single i 1))).trans
    (congrArg (t • ·) (SharpMass.unpair v))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : SharpMass.Action E) (h : ∀ x, Continuous fun g => U g x)

def translations : Action E where
  U L := U (MomentumSpectrum.translate (displacement L))
  zero x := by
    have e : MomentumSpectrum.translate (displacement 0) = 1 :=
      Motion.ext (Matrix.mulVec_zero Gauge.metric) rfl
    rw [e, map_one]
    rfl
  add L K x := by
    have e : displacement (L+K) = displacement L + displacement K :=
      Matrix.mulVec_add _ _ _
    rw [e, show MomentumSpectrum.translate (displacement L + displacement K) =
        MomentumSpectrum.translate (displacement L) * MomentumSpectrum.translate (displacement K) from
        ProjectivePoincare.trans_add _ _, map_mul]
    rfl
  strong x := (h x).comp (ProjectivePoincare.continuous_trans.comp continuous_displacement)

def worldline (v : Four) : Stone.Flow E := axis (translations U h) (energy v)

theorem evolution (v : Four) (t : ℝ) :
    (worldline U h v).U t = U (MomentumSpectrum.translate (t • v)) :=
  congrArg (fun a => U (MomentumSpectrum.translate a)) (observer_line v t)

def PositiveEnergy : Prop := ∀ v, Observer v →
  ∀ x : (Stone.generator (worldline U h v)).domain,
    0 ≤ (⟪x.val, Stone.generator (worldline U h v) x⟫_ℂ).re

variable [CompleteSpace E]

theorem condition :
    PositiveEnergy U h ↔ ∀ x, ∃ ν : Measure Four, IsFiniteMeasure ν ∧
      (∀ᵐ p ∂ν, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0) ∧
      ∀ L, charFunDual ν L = ⟪x, U (MomentumSpectrum.translate (displacement L)) x⟫_ℂ := by
  let T := translations U h
  change (∀ v, Observer v → Positive T (energy v)) ↔ _
  rw [← cone_iff]
  constructor
  · intro c x
    exact ⟨JointMomentum.law T x, inferInstance, c x, JointMomentum.characteristic T x⟩
  · intro c x
    obtain ⟨ν,fin,hc,eq⟩ := c x
    rw [← JointMomentum.unique T x eq]
    exact hc

/-- The input to `AllParticles.all_particles` with no postulated measures. -/
theorem eligible
    (irr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (nt : ∃ a x, U (MomentumSpectrum.translate a) x ≠ x) :
    SharpMass.Eligible U ↔ PositiveEnergy U h :=
  ⟨fun e => (condition U h).mpr e.positive,
   fun p => ⟨h,irr,nt,(condition U h).mp p⟩⟩

def action (f : Lifted →* Unitaries E) : SharpMass.Action E where
  toFun g := operator (f g)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

/-- The spectrum condition applies directly to the lifted representation,
without choosing a continuous family of representatives in advance. -/
theorem projective (ρ : Ordinary →* PU E) (c : Continuous ρ) :
    ∃ f : Lifted →* Unitaries E, (∀ g, (quotient E).π (f g) = ρ (projection g)) ∧
      ∃ hf : ∀ x, Continuous fun g => action f g x,
        PositiveEnergy (action f) hf ↔
          ∀ x, (JointMomentum.law (translations (action f) hf) x).support ⊆ cone := by
  obtain ⟨f,⟨hf,e⟩,_⟩ := SpinorFrames.spin_lift ρ c
  exact ⟨f,e,hf,(support_iff (translations (action f) hf)).symm⟩

end
end FromAxioms.ParticleEnergy
