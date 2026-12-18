import math.BekensteinMass
import math.SealedReadings

/-!
# Looking through an isolated slab from opposite sides

The two scans use the same initial cells. Entropy balance compares
their totals without assuming the entropy flux is pointwise reflection
symmetric. A common continuous focusing allowance is constructed from
the two observed profiles. No smallness estimate on the correction
or identification of this allowance with rest mass is assumed.
-/
namespace Theory
noncomputable section
open Real Set MeasureTheory Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings

namespace SlabReadings

/-- The longitudinal Lorentz boost of a unit-frequency null ray
with either spatial orientation. -/
def boosted (u i : ℝ) := (cosh u - i * sinh u, i * cosh u - sinh u)

def normal (U k : ℝ × ℝ) := U.1 * k.1 - U.2 * k.2
def entropyFlux (s : ℝ) (U k : ℝ × ℝ) := s * normal U k
def stress (ρ p : ℝ) (U k : ℝ × ℝ) :=
  (ρ + p) * (normal U k)^2 - p * normal k k
def width (L : ℝ) (k : ℝ × ℝ) := L/k.1

theorem boost (u i : ℝ) (hi : i = 1 ∨ i = -1) (s ρ p L : ℝ) (U : ℝ × ℝ) :
    ∃ a : ℝ, 0 < a ∧ boosted u i = (a,a*i) ∧
      entropyFlux s U (boosted u i) = a * entropyFlux s U (1,i) ∧
      stress ρ p U (boosted u i) = a^2 * stress ρ p U (1,i) ∧
      width L (boosted u i) = L/a ∧
      entropyFlux s U (boosted u i) * width L (boosted u i) = entropyFlux s U (1,i) * L ∧
      stress ρ p U (boosted u i) * width L (boosted u i)^2 = stress ρ p U (1,i) * L^2 := by
  let a := cosh u - i * sinh u
  have pos : 0 < a := by
    dsimp only [a]
    rcases hi with rfl|rfl <;> rw [Real.cosh_eq,Real.sinh_eq] <;>
      linarith [Real.exp_pos u,Real.exp_pos (-u)]
  have e : boosted u i = (a,a*i) := by
    unfold boosted a
    rcases hi with rfl|rfl <;> congr 1 <;> ring
  have h : entropyFlux s U (boosted u i) = a * entropyFlux s U (1,i) := by
    rw [e]
    simp only [entropyFlux,normal]
    ring
  have k : stress ρ p U (boosted u i) = a^2 * stress ρ p U (1,i) := by
    rw [e]
    simp only [stress,normal]
    ring
  refine ⟨a,pos,e,h,k,rfl,?_⟩
  rw [h,k]
  exact SheetCalibration.rescale a _ _ _ pos

def shearCost (B : Beam) (x : ℝ) :=
  let σ := Raychaudhuri.shear (Raychaudhuri.deformation B.J B.V x)
  (σ * σ).trace

structure ProfileTest (B : Beam) (L : ℝ) : Prop where
  unit : B.area 0 = 1
  parallel : theta B 0 = 0
  energy : ContinuousOn B.energy (Icc 0 L)
  shear : ContinuousOn (shearCost B) (Icc 0 L)
  nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x

/-- The shear is symmetric by construction, so this part of the sign
condition holds for arbitrary screen data, even off the measured ray. -/
theorem shear_nonneg (B : Beam) (x : ℝ) : 0 ≤ shearCost B x :=
  Raychaudhuri.trace_sq_symm_nonneg _ (Raychaudhuri.shear_isSymm _)

theorem ProfileTest.sign {B : Beam} {L : ℝ} (h : ProfileTest B L) (x : ℝ)
    (hx : x ∈ Ioo 0 L) : 0 ≤ B.energy x ∧ 0 ≤ shearCost B x :=
  ⟨h.nonneg x hx,shear_nonneg B x⟩

/-- Injective agreement for the two terms separately is sufficient.
The balance argument only requires equality of their totals. -/
theorem same_budget {a b c d : ℝ} {f : ℝ → ℝ} (inj : Function.Injective f)
    (initial : f a = f c) (production : f b = f d) : a+b = c+d := by
  rw [inj initial,inj production]

def allowance (B C : Beam) (G L x : ℝ) :=
  max (focusingTerm B G x) (focusingTerm C G (L-x)) / (8 * π * G)

/-- Minimality among pointwise upper bounds in the original orientation. -/
theorem least {B C : Beam} {G L x p : ℝ} (hG : 0 < G) :
    allowance B C G L x ≤ p ↔
      focusingTerm B G x ≤ 8*π*G*p ∧ focusingTerm C G (L-x) ≤ 8*π*G*p := by
  rw [allowance,div_le_iff₀ (by positivity : 0 < 8*π*G),mul_comm p,max_le_iff]
end SlabReadings
open SlabReadings

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

open NullStress IsolatedSlab Matrix
namespace SlabReadings

/-- A calibrated local balance test compares each measured rate of
change with the other two transfers in the same cell. -/
def matchesRate (x y : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧ f x = f y

theorem read {x y : ℝ} (h : matchesRate x y) : x = y := by
  obtain ⟨_,inj,_,he⟩ := h
  exact inj he

structure StressTest (T : Stress) (s u : Profile) : Prop where
  cont : Continuous T
  exchange : ∀ z, matchesRate (T z 1 0) (T z 0 1)
  transfers : ∃ a b c d : Profile, Continuous a ∧ Continuous b ∧ Continuous c ∧ Continuous d ∧
    (∀ t x, HasDerivAt (fun v => energy T (v,x)) (a (t,x)) t) ∧
    (∀ t x, HasDerivAt (fun v => current T (t,v)) (b (t,x)) x) ∧
    (∀ t x, HasDerivAt (fun v => current T (v,x)) (c (t,x)) t) ∧
    (∀ t x, HasDerivAt (fun v => pressure T (t,v)) (d (t,x)) x) ∧
    (∀ z, matchesRate (a z) (-(b z + s z))) ∧
    (∀ z, matchesRate (c z) (-(d z + u z)))

theorem conserved {T : Stress} {s u : Profile} (h : StressTest T s u) :
    Conserved T s u := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,dt,dx,dt',dx',e,p⟩ := h.transfers
  refine ⟨h.cont,fun z => read (h.exchange z),
    a,b,c,d,ha,hb,hc,hd,dt,dx,dt',dx',?_,?_⟩
  · intro z
    linarith [read (e z)]
  · intro z
    linarith [read (p z)]

/-- Minimum energy over the time-oriented Lorentz group characterizes
rest, including the zero four-vector. A variation through boosts in
each coordinate gives zero spatial momentum. The remaining inequality
fixes the sign of the energy. -/
theorem minimizing_iff {P : Four} :
    (∀ A : Wigner.timeKeeping, P 0 ≤ (Wigner.toMatrix A *ᵥ P) 0) ↔ AtRest P := by
  constructor
  · intro least
    have test (x y z : ℝ) (axis : x^2 + y^2 + z^2 = 1) (t : ℝ) :
        P 0 ≤ cosh t * P 0 + sinh t * (x * P 1 + y * P 2 + z * P 3) := by
      let p : Four := ![cosh t,sinh t*x,sinh t*y,sinh t*z]
      have shell : Wigner.interval p = -(1:ℝ)^2 := by
        change -(cosh t)^2 + (sinh t*x)^2 + (sinh t*y)^2 + (sinh t*z)^2 = _
        linear_combination (sinh t)^2 * axis - Real.cosh_sq_sub_sinh_sq t
      have hp : 0 < p 0 := Real.cosh_pos _
      let A := Wigner.mkFrame _ (Wigner.boost_isFrame one_pos shell hp)
        (Wigner.boost_time one_pos hp)
      refine (least A).trans_eq ?_
      rw [show Wigner.toMatrix A = Wigner.boost 1 p from rfl]
      simp [Wigner.boost,p,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
      <;> ring
    have component (x y z : ℝ) (axis : x^2 + y^2 + z^2 = 1) :
        x * P 1 + y * P 2 + z * P 3 = 0 := by
      let v := x * P 1 + y * P 2 + z * P 3
      have m : IsLocalMin (fun t => cosh t * P 0 + sinh t * v) 0 := by
        filter_upwards with t
        simpa [v] using test x y z axis t
      have d := ((Real.hasDerivAt_cosh 0).mul_const (P 0)).add
        ((Real.hasDerivAt_sinh 0).mul_const v)
      simpa [v] using m.hasDerivAt_eq_zero d
    have a : P 1 = 0 := by simpa using component 1 0 0 (by norm_num)
    have b : P 2 = 0 := by simpa using component 0 1 0 (by norm_num)
    have c : P 3 = 0 := by simpa using component 0 0 1 (by norm_num)
    refine ⟨?_,a,b,c⟩
    have e : P 0 ≤ cosh 1 * P 0 := by simpa [a] using test 1 0 0 (by norm_num) 1
    by_contra! neg
    have gt : 1 < cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
    exact e.not_gt (by simpa using mul_lt_mul_of_neg_right gt neg)
  · rintro ⟨e,a,b,c⟩ A
    have h := (Wigner.isFrame_toMatrix A).one_le_time (Wigner.toMatrix_time A)
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,a,b,c] using
      mul_le_mul_of_nonneg_right h e

end SlabReadings

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

namespace SlabReadings

def measuredMomentum (T : X → Stress) (L : ℝ) : Four :=
  ![∫ y, initial (energy (T y)) L ∂Measure.count,
    ∫ y, initial (current (T y)) L ∂Measure.count,
    ∫ y, initial (transverse (T y) 2) L ∂Measure.count,
    ∫ y, initial (transverse (T y) 3) L ∂Measure.count]

theorem momentum_empty [IsEmpty X] (T : X → Stress) (L : ℝ) :
    measuredMomentum T L = 0 := by
  ext i
  fin_cases i <;> simp [measuredMomentum,integral_count]

end SlabReadings
end
end Theory
