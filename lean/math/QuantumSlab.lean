import math.QuantumSheet
import math.FiniteSlab

/-!
# Decoding and the width of a finite slab

The two outgoing entropy fluxes and the two stress transfers have
different signs in the bound. An isolated body in its rest frame gives a
bound in terms of invariant mass. The general result uses a component
of four-momentum and applies without either restriction.
-/
namespace Theory.QuantumDecoding
noncomputable section
open Real Set MeasureTheory Matrix Shannon TraceDistance Holevo Spacelike
  LightSheets Bekenstein BekensteinMass NullStress IsolatedSlab SlabReadings

variable {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]
  {p : I → ℝ} {ρ : I → Matrix N N ℂ} {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ}
  {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {G ℏ R : ℝ} {S : Sweep (Measure.count (α := X))} {C : Cones X} {r : X → Set ℝ}
  {D : Body (Measure.count (α := X)) (2*R)} {B : X → Beam}

/-- A direction-dependent bound. The measurement, channel, decoder and
prior can be chosen independently of the basis used to read the slice. -/
theorem slab_bound (c : Code p ρ) (reader : Reader K E) (guess : Y → I)
    (U : Matrix.unitaryGroup N ℂ)
    (read : shannon 1 (readIn U (average p ρ)) = S.regionEntropy r)
    (hp : C.Covers S.L r) (width : ∀ y, S.L y = 2*R)
    (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples S.B)
    (pair : Paired Measure.count (fun y => (S.B y).withRate) (fun y => (B y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (S.B y) (2*R) ∧ ProfileTest (B y) (2*R))
    (optics : ∀ y, (S.B y).withRate.Conditions G ℏ (2*R) ∧
      (B y).withRate.Conditions G ℏ (2*R))
    (rev : ∀ y, ∀ x ∈ Icc 0 (2*R), (B y).energy x = (S.B y).energy (2*R-x)) :
    demand p ρ (Fano.error p (law ρ K E) guess) + S.produced ≤
      2 * π * R * (netEnergy D +
        ∫ y, (∫ x in 0..2*R, shearAllowance (S.B y) (B y) G (2*R) x) ∂Measure.count) / ℏ +
      S.endFlux + S.sideFlux := by
  refine (swept c reader guess U read hp Integrable.of_finite).trans ?_
  apply add_le_add_left
  apply add_le_add_left
  simp only [Sweep.sheetEntropy,width]
  exact directional_width hg hh obs pair profiles optics rev

/-- The perfect-message count in an isolated slab. Entropy production
and incoherent mixing decrease the count even for a noiseless decoder. -/
theorem rest_count (c : Code (Fano.uniform I) ρ) (reader : Reader K E) (guess : Y → I)
    (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0)
    (U : Matrix.unitaryGroup N ℂ)
    (read : shannon 1 (readIn U (average (Fano.uniform I) ρ)) = S.regionEntropy r)
    (hp : C.Covers S.L r) (width : ∀ y, S.L y = 2*R) (closed : S.NoLeakage)
    (hg : 0 < G) (hh : 0 < ℏ) (obs : D.Samples S.B)
    (iso : D.Isolated) (rest : AtRest D.momentum)
    (pair : Paired Measure.count (fun y => (S.B y).withRate) (fun y => (B y).withRate) (2*R))
    (profiles : ∀ y, ProfileTest (S.B y) (2*R) ∧ ProfileTest (B y) (2*R))
    (optics : ∀ y, (S.B y).withRate.Conditions G ℏ (2*R) ∧
      (B y).withRate.Conditions G ℏ (2*R))
    (rev : ∀ y, ∀ x ∈ Icc 0 (2*R), (B y).energy x = (S.B y).energy (2*R-x)) :
    (Fintype.card I : ℝ) ≤ exp (2 * π * R * (mass D.momentum +
      ∫ y, (∫ x in 0..2*R, shearAllowance (S.B y) (B y) G (2*R) x) ∂Measure.count) / ℏ -
        withinCode (Fano.uniform I) ρ - S.produced) := by
  by_cases hz : Fintype.card I = 0
  · simp [hz,Real.exp_nonneg]
  have pos := Nat.pos_of_ne_zero hz
  have bound := slab_bound c reader guess U read hp width hg hh obs pair profiles optics rev
  rw [ok,demand,Fano.uniform_value pos,qaryEntropy_zero,sub_zero,netEnergy_rest iso rest] at bound
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mp
  linarith [closed.1,closed.2]

end
end Theory.QuantumDecoding
