import math.QuantumDecoding
import math.QuantumRegister
import math.LocalizedEntropy

/-!
# Finite quantum messages on a spacelike slice

The link between the two mathematical models is an equality of numbers.
A basis measurement of the mean state has the entropy assigned to the
chosen region. It need not be an eigenbasis or the decoder's measurement.
The entropy produced during the sweep and the signed boundary fluxes are
kept separate.
-/
namespace Theory
noncomputable section
open Real Matrix Shannon TraceDistance Holevo Spacelike MeasureTheory Set
  QuantumDecoding LightSheets

namespace QuantumDecoding
variable {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]
  {p : I → ℝ} {ρ : I → Matrix N N ℂ} {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ}
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Sweep μ}
  {C : Cones X} {r : X → Set ℝ} {G ℏ : ℝ}

/-- Losses through the other boundaries are counted with their signs. -/
theorem swept (c : Code p ρ) (q : Reader K E) (guess : Y → I)
    (U : Matrix.unitaryGroup N ℂ) (matchEntropy : shannon 1 (readIn U (average p ρ)) =
      D.regionEntropy r) (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ) :
    demand p ρ (Fano.error p (law ρ K E) guess) + D.produced ≤
      D.sheetEntropy + D.endFlux + D.sideFlux := by
  rw [← D.balance]
  exact add_le_add_left (((basis_bound c q guess U).trans_eq matchEntropy).trans
    (D.region_le_slice hp hr)) _

/-- A noisy quantum memory fits the area difference after accounting
for its mixing entropy, decoder errors, production and boundary losses. -/
theorem area (c : Code p ρ) (q : Reader K E) (guess : Y → I)
    (U : Matrix.unitaryGroup N ℂ) (matchEntropy : shannon 1 (readIn U (average p ρ)) =
      D.regionEntropy r) (hp : C.Covers D.L r)
    (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ)
    (hg : 0 < G) (hh : 0 < ℏ)
    (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (finite : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    demand p ρ (Fano.error p (law ρ K E) guess) + D.produced ≤
      (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) + D.endFlux + D.sideFlux :=
  (add_le_add_left ((basis_bound c q guess U).trans_eq matchEntropy) _).trans
    (D.projection_with_boundary hp hr hg hh optics finite)

/-- With no leakage and perfect recovery, both the residual entropy
inside the messages and entropy production reduce the available count. -/
theorem perfect_count (c : Code (Fano.uniform I) ρ) (q : Reader K E) (guess : Y → I)
    (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0)
    (U : Matrix.unitaryGroup N ℂ) (matchEntropy :
      shannon 1 (readIn U (average (Fano.uniform I) ρ)) = D.regionEntropy r)
    (hp : C.Covers D.L r) (hr : Integrable (fun y => (D.j y).onSlice (r y)) μ)
    (closed : D.NoLeakage) (hg : 0 < G) (hh : 0 < ℏ)
    (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (finite : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    (Fintype.card I : ℝ) ≤ exp ((D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) -
      withinCode (Fano.uniform I) ρ - D.produced) := by
  by_cases hz : Fintype.card I = 0
  · simp [hz, Real.exp_nonneg]
  have pos := Nat.pos_of_ne_zero hz
  have bound := area c q guess U matchEntropy hp hr hg hh optics finite
  rw [ok,demand,Fano.uniform_value pos,qaryEntropy_zero,sub_zero] at bound
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mp
  linarith [closed.1,closed.2]

end QuantumDecoding

namespace StorageReadings.Register
variable {W : ℕ} (R : Register W)

/-- Every tagged register supplies the states and an actual decoder.
The construction uses the identity channel and the tag of a basis outcome. -/
theorem perfect_code :
    Code (Fano.uniform (Fin W)) R.state ∧
    Reader (fun _ : Unit => (1 : Matrix (Fin R.size) (Fin R.size) ℂ)) R.project ∧
    Fano.error (Fano.uniform (Fin W)) (law R.state (fun _ : Unit => 1) R.project) R.tag = 0 := by
  refine ⟨⟨Fano.uniform_nonneg,Fano.uniform_sum (by simpa using R.messages),
    fun i => (R.density i).1,fun i => (R.density i).2⟩,
    ⟨by simp,R.measurement.1,R.measurement.2⟩,?_⟩
  have idChannel : law R.state (fun _ : Unit => (1 : Matrix (Fin R.size) (Fin R.size) ℂ))
      R.project = fun i => readout R.project (R.state i) := by
    funext i
    simp [law,QuantumChannels.evolve]
  rw [idChannel]
  exact R.exact_decode

theorem coordinate_entropy :
    shannon 1 (readIn 1 (average (Fano.uniform (Fin W)) R.state)) = entropy R := by
  rw [mixture]
  simp [readIn,shannon,entropy,Finset.sum_neg_distrib]

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {G ℏ : ℝ}

/-- No extra code or readout assumptions are needed for a tagged register. -/
theorem area_count (C : Cones X) (bounded : ∀ y, r y ⊆ Icc 0 (D.L y))
    (measurable : ∀ y, MeasurableSet (r y)) (read : D.regionEntropy r = entropy R)
    (closed : D.NoLeakage) (hg : 0 < G) (hh : 0 < ℏ)
    (optics : ∀ y, (D.B y).Conditions G ℏ (D.L y)) :
    (W:ℝ) ≤ exp ((D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) -
      withinCode (Fano.uniform (Fin W)) R.state - D.produced) := by
  obtain ⟨past,_,_,_,_,_,finite,_⟩ := localized_of_register C R bounded measurable read
  obtain ⟨code,reader,ok⟩ := R.perfect_code
  simpa only [Fintype.card_fin] using perfect_count code reader R.tag ok 1
    (R.coordinate_entropy.trans read.symm) past finite closed hg hh
    (Measure.ae_count_iff.mpr optics) Integrable.of_finite

end StorageReadings.Register
end
end Theory
