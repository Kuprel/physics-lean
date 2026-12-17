import FromAxioms.BekensteinMass
import FromAxioms.SealedReadings
import FromAxioms.SheetCalibration

/-!
# Looking through an isolated slab from opposite sides

The two scans use the same initial cells. Entropy balance compares
their totals without assuming the entropy flux is pointwise reflection
symmetric. A common continuous focusing allowance is constructed from
the two observed profiles. No smallness estimate on the correction
or identification of this allowance with rest mass is assumed.
-/
namespace FromAxioms
noncomputable section
open Real Set MeasureTheory SourceNode Spacelike LightSheets NullSlabFlux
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
  sign : ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x ∧ 0 ≤ shearCost B x

def allowance (B C : Beam) (G L x : ℝ) :=
  max (focusingTerm B G x) (focusingTerm C G (L-x)) / (8 * π * G)

theorem slab {B C : Beam} {G ℏ L : ℝ} (hG : 0 < G) (b : ProfileTest B L)
    (c : ProfileTest C L) (geom : OpticsTest B G L) (flux : beamTest B G ℏ L) :
    Slab B G ℏ L (allowance B C G L) := by
  have cont {A : Beam} (h : ProfileTest A L) :
      ContinuousOn (focusingTerm A G) (Icc 0 L) :=
    h.shear.add ((continuousOn_const (c := 8 * π * G)).mul h.energy)
  have rev : ContinuousOn (fun x => focusingTerm C G (L-x)) (Icc 0 L) :=
    (cont c).comp (f := fun x : ℝ => L-x) (s := Icc 0 L)
      (continuousOn_const.sub continuousOn_id)
      (fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  refine ⟨conditions geom flux,b.unit,b.parallel,((cont b).sup rev).div_const (8*π*G),?_⟩
  intro x hx
  refine ⟨add_nonneg (b.sign x hx).2 (mul_nonneg (by positivity) (b.sign x hx).1),?_⟩
  rw [allowance,mul_div_cancel₀ _ (by positivity : 8*π*G ≠ 0)]
  exact le_max_left _ _

/-- Minimality among pointwise upper bounds in the original orientation. -/
theorem least {B C : Beam} {G L x p : ℝ} (hG : 0 < G) :
    allowance B C G L x ≤ p ↔
      focusingTerm B G x ≤ 8*π*G*p ∧ focusingTerm C G (L-x) ≤ 8*π*G*p := by
  rw [allowance,div_le_iff₀ (by positivity : 0 < 8*π*G),mul_comm p,max_le_iff]

end SlabReadings
open SlabReadings

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

/-- Compare the initial entropy and integrated production in each
physical cell before reading either outgoing entropy. -/
structure SourceNode.A19.scans (j k : X → Current) (B C : X → Beam) (L : ℝ) : Prop where
  outward : A19.sealedArray j B (fun _ => L)
  inward : A19.sealedArray k C (fun _ => L)
  profiles : ∀ y, ProfileTest (B y) L ∧ ProfileTest (C y) L
  sameCell : ∀ y, ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
    f (initial (j y).u L) = f (initial (k y).u L) ∧
    f (through (j y).production L) = f (through (k y).production L)

namespace SlabReadings
open SealedReadings
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem balance (test : A19.sealedArray j B (fun _ => L)) :
    (∫ y, (B y).entropy L ∂Measure.count) =
      ∫ y, (initial (j y).u L + through (j y).production L) ∂Measure.count := by
  have h := (sweep test).balance
  rw [(closed_entropy_current test).1,(closed_entropy_current test).2.1,add_zero,add_zero] at h
  exact h.symm.trans (integral_add (sweep test).finiteSlice (sweep test).finiteProduction).symm

theorem opposing_light_sheets (lab : A19.scans j k B C L) :
    Paired Measure.count B C L := by
  refine ⟨Integrable.of_finite,Integrable.of_finite,?_⟩
  rw [balance lab.outward,balance lab.inward]
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨_,inj,_,a,b⟩ := lab.sameCell y
  rw [inj a,inj b]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem budgets {G ℏ : ℝ} (hG : 0 < G) (lab : A19.scans j k B C L)
    (geom : ∀ y, OpticsTest (B y) G L ∧ OpticsTest (C y) G L)
    (flux : ∀ y, beamTest (B y) G ℏ L ∧ beamTest (C y) G ℏ L) (y : X) :
    Slab (B y) G ℏ L (allowance (B y) (C y) G L) ∧
    Slab (C y) G ℏ L (fun x => allowance (B y) (C y) G L (L-x)) := by
  obtain ⟨b,c⟩ := lab.profiles y
  refine ⟨slab hG b c (geom y).1 (flux y).1,?_⟩
  have rev : (fun x => allowance (B y) (C y) G L (L-x)) =
      allowance (C y) (B y) G L := by
    funext x
    rw [allowance,allowance,sub_sub_cancel,max_comm]
  rw [rev]
  exact slab hG c b (geom y).2 (flux y).2

end SlabReadings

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

/-- Positive timelike momentum with minimum energy among the
time-oriented frames has zero spatial part. -/
theorem minimizing {P : Four} (he : 0 < P 0) (ht : Wigner.interval P < 0)
    (h : ∀ A : Wigner.timeKeeping, P 0 ≤ (Wigner.toMatrix A *ᵥ P) 0) :
    AtRest P := by
  obtain ⟨A,hA⟩ := rest_frame he ht
  have le := h A
  rw [hA] at le
  change P 0 ≤ mass P at le
  have sq := pow_le_pow_left₀ he.le le 2
  rw [mass,Real.sq_sqrt (neg_nonneg.mpr ht.le),Wigner.interval] at sq
  refine ⟨he.le,?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg (P 1),sq_nonneg (P 2),sq_nonneg (P 3)]

end SlabReadings

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

namespace SlabReadings

def measuredMomentum (T : X → Stress) (L : ℝ) : Four :=
  ![∫ y, initial (energy (T y)) L ∂Measure.count,
    ∫ y, initial (current (T y)) L ∂Measure.count,
    ∫ y, initial (transverse (T y) 2) L ∂Measure.count,
    ∫ y, initial (transverse (T y) 3) L ∂Measure.count]

end SlabReadings

/-- The second beam visits the same stationary cells in the reverse
order. Stress is expressed in the common coordinates of the body.
The width is taken in an energy-minimizing inertial frame. -/
structure SourceNode.A19.slabStress (T : X → Stress) (s u : X → Profile)
    (B C : X → Beam) (L : ℝ) : Prop where
  length : 0 < L
  cell : ∀ y, StressTest (T y) (s y) (u y)
  ends : ∀ y, ∀ t ∈ Icc 0 L, current (T y) (t,L) = 0 ∧ pressure (T y) (t,L) = 0
  internal : ∃ f : X → X → ℝ, ∀ y, through (s y - u y) L = ∑ z, (f y z - f z y)
  sample : ∀ y, ∀ x ∈ Icc 0 L, (B y).T x = T y (x,x) ∧ (C y).T (L-x) = T y (x,x)
  future : 0 < measuredMomentum T L 0
  timelike : Wigner.interval (measuredMomentum T L) < 0
  minimum : ∀ A : Wigner.timeKeeping,
    measuredMomentum T L 0 ≤ (Wigner.toMatrix A *ᵥ measuredMomentum T L) 0

namespace SlabReadings
variable (test : A19.slabStress T s u B C L)

def body : Body (Measure.count (α := X)) L where
  T := T
  sideE := s
  sideP := u
  length := test.length.le
  conservation := Measure.ae_count_iff.mpr fun y => conserved (test.cell y)
  finiteE := Integrable.of_finite
  finiteP := fun _ _ => Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite

theorem isolated_rest_frame_slab :
    (body test).Isolated ∧ AtRest (body test).momentum ∧ (body test).Samples B ∧
      (∀ y, ∀ x ∈ Icc 0 L, (C y).T (L-x) = (body test).T y (x,x)) := by
  refine ⟨(body test).isolated (Measure.ae_count_iff.mpr test.ends) ?_,
    minimizing test.future test.timelike test.minimum,
    Measure.ae_count_iff.mpr fun y x hx => (test.sample y x hx).1,
    fun y x hx => (test.sample y x hx).2⟩
  obtain ⟨f,rows⟩ := test.internal
  rw [Body.sideFlux,integral_count]
  change (∑ y, through (s y - u y) L) = 0
  simp only [rows,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

/-- The excess of the common allowance over the measured null
stress stays explicit in the width estimate. -/
theorem width_bound {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (lab : A19.scans j k B C (2*R)) (sample : A19.slabStress T s u B C (2*R))
    (geom : ∀ y, OpticsTest (B y) G (2*R) ∧ OpticsTest (C y) G (2*R))
    (flux : ∀ y, beamTest (B y) G ℏ (2*R) ∧ beamTest (C y) G ℏ (2*R)) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * (mass (body sample).momentum +
        ∫ y, ((∫ x in 0..2*R, allowance (B y) (C y) G (2*R) x) -
          (∫ x in 0..2*R, (B y).energy x)) ∂Measure.count) / ℏ := by
  obtain ⟨iso,rest,obs,_⟩ := isolated_rest_frame_slab sample
  have h := corrected obs hg hh (opposing_light_sheets lab)
    (fun y => allowance (B y) (C y) G (2*R))
    (Measure.ae_count_iff.mpr fun y => (budgets hg lab geom flux y).1)
    (Measure.ae_count_iff.mpr fun y => (budgets hg lab geom flux y).2)
    Integrable.of_finite
  rw [rest_value rest,iso.1,iso.2,add_zero,sub_zero] at h
  exact h

omit [MeasurableSingletonClass X] in
include test in
theorem reflected (y : X) (x : ℝ) (hx : x ∈ Icc 0 L) :
    (C y).energy x = (B y).energy (L-x) := by
  obtain ⟨outward,inward⟩ := test.sample y (L-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  rw [sub_sub_cancel] at inward
  rw [Beam.energy,Beam.energy,inward,outward]

theorem shear_free_width {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (lab : A19.scans j k B C (2*R)) (sample : A19.slabStress T s u B C (2*R))
    (geom : ∀ y, OpticsTest (B y) G (2*R) ∧ OpticsTest (C y) G (2*R))
    (flux : ∀ y, beamTest (B y) G ℏ (2*R) ∧ beamTest (C y) G ℏ (2*R))
    (straight : ∀ y, ∀ x ∈ Ioo 0 (2*R),
      Raychaudhuri.shear (Raychaudhuri.deformation (B y).J (B y).V x) = 0 ∧
      Raychaudhuri.shear (Raychaudhuri.deformation (C y).J (C y).V x) = 0) :
    (∫ y, (B y).entropy (2*R) ∂Measure.count) ≤
      2 * π * R * mass (body sample).momentum / ℏ := by
  obtain ⟨iso,rest,obs,_⟩ := isolated_rest_frame_slab sample
  refine isolated_body obs iso rest hg hh (opposing_light_sheets lab)
    (Measure.ae_count_iff.mpr ?_) (Measure.ae_count_iff.mpr ?_)
    (Measure.ae_count_iff.mpr (reflected sample))
  · intro y
    have p := (lab.profiles y).1
    exact ⟨conditions (geom y).1 (flux y).1,p.unit,p.parallel,p.energy,
      fun x hx => (p.sign x hx).1,fun x hx => (straight y x hx).1⟩
  · intro y
    have p := (lab.profiles y).2
    exact ⟨conditions (geom y).2 (flux y).2,p.unit,p.parallel,p.energy,
      fun x hx => (p.sign x hx).1,fun x hx => (straight y x hx).2⟩

end SlabReadings
end
end FromAxioms
