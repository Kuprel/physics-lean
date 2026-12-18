import math.StorageReadings
import math.EntropyReadings

/-!
# A finite array with sealed ends and paired side transfers

Local entropy production is the limit of a measured relative entropy
per cell. Horizontal transfers need not be inward on each individual
ray. Only their sum over the entire array vanishes.
-/
namespace Theory
noncomputable section
open Set Filter Topology MeasureTheory Spacelike LightSheets NullSlabFlux
  EntropyReadings

namespace SealedReadings

/-- On a finite set, arbitrary signed pairwise transfers describe
exactly the currents with zero sum. In the reverse direction all
transfers can be routed through a single cell. -/
theorem transfers_iff {X : Type*} [Fintype X] (v : X → ℝ) :
    (∃ f : X → X → ℝ, ∀ y, v y = ∑ z, (f y z - f z y)) ↔ ∑ y, v y = 0 := by
  classical
  constructor
  · rintro ⟨f,rows⟩
    simp only [rows,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  · intro total
    cases isEmpty_or_nonempty X with
    | inl empty => exact ⟨fun _ _ => 0,fun y => isEmptyElim y⟩
    | inr live =>
      obtain ⟨o⟩ := live
      refine ⟨fun y z => if z = o then v y else 0, fun y => ?_⟩
      rw [Finset.sum_sub_distrib]
      by_cases e : y = o <;> simp [e,total]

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
end
end Theory
