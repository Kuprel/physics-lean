import FromAxioms.StorageReadings
import FromAxioms.EntropyReadings

/-!
# A finite array with sealed ends and paired side transfers

Local entropy production is the limit of a measured relative entropy
per cell. Horizontal transfers need not be inward on each individual
ray. Only their sum over the entire array vanishes.
-/
namespace FromAxioms
noncomputable section
open Set Filter Topology MeasureTheory Spacelike LightSheets NullSlabFlux
  SourceNode EntropyReadings

namespace SealedReadings

def productionTest (d : ℝ) : Prop :=
  ∃ (p : ℕ → Probe) (w : ℕ → ℝ), (∀ n, 0 < w n) ∧
    Tendsto (fun n => w n * ((p n).cost - (p n).change)) atTop (𝓝 d)

theorem second_law {d : ℝ} (test : productionTest d) : 0 ≤ d := by
  obtain ⟨p,w,pos,reading⟩ := test
  exact ge_of_tendsto reading (Eventually.of_forall fun n =>
    mul_nonneg (pos n).le (sub_nonneg.mpr (relative _)))

/-- Compare area and normal current against a common binary scale. -/
def compareAt (j : Current) (B : Beam) (x : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ u, f u ∈ Icc (0:ℝ) 1) ∧
    f (j.area (x,x)) = f (B.area x) ∧
    f (j.density (x,x) - j.flow (x,x)) = f (B.s x)

structure RayTest (j : Current) (B : Beam) (L : ℝ) : Prop where
  length : 0 < L
  smooth : Continuous j.u ∧ Continuous j.v ∧ Continuous j.dt ∧
    Continuous j.dx ∧ Continuous j.side
  time : ∀ t x, HasDerivAt (fun r => j.u (r,x)) (j.dt (t,x)) t
  space : ∀ t x, HasDerivAt (fun r => j.v (t,r)) (j.dx (t,x)) x
  streams : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x,
    ∃ s a : ℝ, 0 ≤ s ∧ a ∈ Icc (0:ℝ) 1 ∧ j.u (t,x) = s ∧ j.v (t,x) = a*s
  probe : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, productionTest (j.production (t,x))
  matchCut : ∀ x ∈ Icc 0 L, compareAt j B x
  endFace : ∀ t ∈ Icc 0 L, j.area (t,L) = 0 ∨ j.flow (t,L) = 0

theorem along {j : Current} {B : Beam} {L : ℝ} (test : RayTest j B L) :
    j.Along B L := by
  obtain ⟨u,v,dt,dx,side⟩ := test.smooth
  refine ⟨test.length.le,u,v,dt,dx,side,test.time,test.space,?_,
    fun x hx t ht => second_law (test.probe x hx t ht),?_,?_⟩
  · intro x hx t ht
    obtain ⟨s,a,hs,ha,e,f⟩ := test.streams x hx t ht
    rw [e,f]
    exact ⟨mul_nonneg ha.1 hs,mul_le_of_le_one_left hs ha.2⟩
  · intro x hx
    obtain ⟨_,inj,_,area,_⟩ := test.matchCut x hx
    exact inj area
  · intro x hx
    obtain ⟨_,inj,_,_,normal⟩ := test.matchCut x hx
    exact inj normal

end SealedReadings

open SealedReadings
variable {X : Type} [Fintype X]

/-- Each ordered transfer is counted once at departure and once with
the opposite sign at arrival. A single side need not have zero flux. -/
structure SourceNode.A19.sealedArray (j : X → Current) (B : X → Beam) (L : X → ℝ) :
    Prop where
  rays : ∀ y, RayTest (j y) (B y) (L y)
  transfers : ∃ f : X → X → ℝ,
    ∀ y, through (j y).side (L y) = ∑ z, (f y z - f z y)

namespace SealedReadings

variable {j : X → Current} {B : X → Beam} {L : X → ℝ}
  (lab : A19.sealedArray j B L)

include lab in
theorem sides : ∑ y, through (j y).side (L y) = 0 := by
  obtain ⟨f,rows⟩ := lab.transfers
  simp only [rows,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

include lab in
theorem no_end_flux (y : X) : face (j y).v (L y) = 0 := by
  apply (along (lab.rays y)).end_closed
  intro t ht
  exact mul_eq_zero.mpr ((lab.rays y).endFace t ht)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

def sweep : Sweep (Measure.count (α := X)) where
  j := j
  B := B
  L := L
  length y := (lab.rays y).length
  localLaw := Measure.ae_count_iff.mpr fun y => along (lab.rays y)
  finiteSlice := Integrable.of_finite
  finiteProduction := Integrable.of_finite
  finiteEnd := Integrable.of_finite
  finiteSide := Integrable.of_finite
  finiteArea := Integrable.of_finite

theorem closed_entropy_current :
    (sweep lab).endFlux = 0 ∧ (sweep lab).sideFlux = 0 ∧ (sweep lab).NoLeakage := by
  have he : (sweep lab).endFlux = 0 := by
    simp only [Sweep.endFlux,sweep,integral_count,no_end_flux lab,Finset.sum_const_zero]
  have hs : (sweep lab).sideFlux = 0 := by
    rw [Sweep.sideFlux,integral_count]
    exact sides lab
  exact ⟨he,hs,he.le,hs.le⟩

theorem crosses (C : Cones X) {r : X → Set ℝ} {W : ℕ}
    (memory : A19.storage (sweep lab) r W) :
    Real.log W ≤ (sweep lab).sheetEntropy :=
  StorageReadings.crosses C memory (closed_entropy_current lab).2.2

theorem area (C : Cones X) {r : X → Set ℝ} {W : ℕ}
    (memory : A19.storage (sweep lab) r W) {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (geom : ∀ y, OpticsTest (B y) G (L y)) (flux : ∀ y, beamTest (B y) G ℏ (L y)) :
    Real.log W ≤ ((sweep lab).boundaryArea - (sweep lab).finalArea) / (4 * (G * ℏ)) := by
  obtain ⟨past,_,fit,_,_,_,finite,_⟩ := StorageReadings.localized_record C memory
  exact fit.trans (EntropyReadings.projection (sweep lab) past finite
    (closed_entropy_current lab).2.2 hG hh
    (Measure.ae_count_iff.mpr geom) (Measure.ae_count_iff.mpr flux) Integrable.of_finite)

end SealedReadings
end
end FromAxioms
