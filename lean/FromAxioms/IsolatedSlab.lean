import FromAxioms.NullStress

/-!
# The integrated focusing budget and the rest mass

The total four-momentum is computed on the initial spacelike slice.
Conservation converts the integral along a null cut into E − P¹ minus
outgoing flux. Transverse redistribution between rays is permitted.
A shear or other excess budget is kept separate from the matter term.
-/

namespace FromAxioms.IsolatedSlab
noncomputable section
open NullSlabFlux NullStress LightSheets Bekenstein MeasureTheory Set
open scoped Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {L : ℝ}

def transverse (T : Stress) (i : Fin 4) : Profile := fun z => -T z 0 i

structure Body (μ : Measure X) (L : ℝ) where
  T : X → Stress
  sideE : X → Profile
  sideP : X → Profile
  length : 0 ≤ L
  conservation : ∀ᵐ y ∂μ, Conserved (T y) (sideE y) (sideP y)
  finiteE : Integrable (fun y => initial (energy (T y)) L) μ
  finiteP : ∀ i : Fin 4, i ≠ 0 → Integrable (fun y => initial (transverse (T y) i) L) μ
  finiteEnd : Integrable (fun y => face (current (T y) - pressure (T y)) L) μ
  finiteSide : Integrable (fun y => through (sideE y - sideP y) L) μ

namespace Body

variable (D : Body μ L)

def momentum : Four :=
  ![∫ y, initial (energy (D.T y)) L ∂μ,
    ∫ y, initial (current (D.T y)) L ∂μ,
    ∫ y, initial (transverse (D.T y) 2) L ∂μ,
    ∫ y, initial (transverse (D.T y) 3) L ∂μ]

def endFlux := ∫ y, face (current (D.T y) - pressure (D.T y)) L ∂μ
def sideFlux := ∫ y, through (D.sideE y - D.sideP y) L ∂μ

def matter (y : X) := cut (nullFlux (D.T y)) L

theorem balance :
    Integrable D.matter μ ∧
      (∫ y, D.matter y ∂μ) = D.momentum 0 - D.momentum 1 - (D.endFlux + D.sideFlux) := by
  have hp : Integrable (fun y => initial (current (D.T y)) L) μ := D.finiteP 1 (by decide)
  have hi := D.finiteE.sub hp
  have ho := D.finiteEnd.add D.finiteSide
  have e : D.matter =ᵐ[μ] fun y =>
      initial (energy (D.T y)) L - initial (current (D.T y)) L -
        (face (current (D.T y) - pressure (D.T y)) L + through (D.sideE y - D.sideP y) L) :=
    D.conservation.mono fun _ h => cut_eq h D.length
  refine ⟨(hi.sub ho).congr e.symm,?_⟩
  rw [integral_congr_ae e]
  refine (integral_sub hi ho).trans ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [integral_sub D.finiteE hp, integral_add D.finiteEnd D.finiteSide]
  rfl

/-- No net leakage through either kind of boundary. -/
def Isolated := D.endFlux = 0 ∧ D.sideFlux = 0

theorem isolated (he : ∀ᵐ y ∂μ, ∀ t ∈ Icc 0 L,
    current (D.T y) (t,L) = 0 ∧ pressure (D.T y) (t,L) = 0)
    (hs : D.sideFlux = 0) : D.Isolated := by
  refine ⟨?_,hs⟩
  unfold endFlux
  apply integral_eq_zero_of_ae
  filter_upwards [he] with y h
  exact end_zero D.length (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)

/-- An internal transfer between transverse cells leaves no side loss,
even when the individual rays exchange energy and longitudinal momentum. -/
theorem internal [SFinite μ] (J : X → X → ℝ)
    (hj : Integrable (Function.uncurry J) (μ.prod μ))
    (ha : ∀ y z, J y z = -J z y)
    (hb : ∀ᵐ y ∂μ, through (D.sideE y - D.sideP y) L = ∫ z, J y z ∂μ) :
    D.sideFlux = 0 := by
  unfold sideFlux
  rw [integral_congr_ae hb]
  have hs : (∫ z, ∫ y, J y z ∂μ ∂μ) = -(∫ z, ∫ y, J z y ∂μ ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => ha _ _)
  have e := (integral_integral_swap hj).trans hs
  exact eq_zero_of_neg_eq e.symm

theorem rest_mass (hi : D.Isolated) (hr : AtRest D.momentum) :
    (∫ y, D.matter y ∂μ) = mass D.momentum := by
  rw [D.balance.2,hi.1,hi.2,add_zero,sub_zero,rest_value hr]

def Samples (B : X → Beam) :=
  ∀ᵐ y ∂μ, ∀ x ∈ Icc 0 L, (B y).T x = D.T y (x,x)

variable {D} {B : X → Beam}

theorem Samples.cut (h : D.Samples B) :
    (fun y => ∫ x in 0..L, (B y).energy x) =ᵐ[μ] D.matter := by
  filter_upwards [h] with y hy
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le D.length]
  intro x hx
  change (B y).energy x = nullFlux (D.T y) (x,x)
  rw [Beam.energy,hy x hx]
  rfl

/-- The matter contribution to the measured focusing budget. -/
theorem Samples.measured (h : D.Samples B) (hi : D.Isolated) (hr : AtRest D.momentum) :
    (∫ y, (∫ x in 0..L, (B y).energy x) ∂μ) = mass D.momentum :=
  (integral_congr_ae h.cut).trans (D.rest_mass hi hr)

/-- No equality between the mass and an arbitrary upper bound is used. -/
theorem Samples.corrected (h : D.Samples B) (P : X → ℝ → ℝ)
    (he : Integrable (fun y => ∫ x in 0..L, P y x) μ) :
    (∫ y, (∫ x in 0..L, P y x) ∂μ) =
      D.momentum 0 - D.momentum 1 - (D.endFlux + D.sideFlux) +
        ∫ y, ((∫ x in 0..L, P y x) - (∫ x in 0..L, (B y).energy x)) ∂μ := by
  rw [integral_sub he (D.balance.1.congr h.cut.symm), integral_congr_ae h.cut,D.balance.2]
  ring

end Body

end
end FromAxioms.IsolatedSlab
