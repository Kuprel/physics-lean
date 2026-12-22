import CheckUnit

/-!
# An obstruction to a gap in terms of the two wall losses

A zero energy decay rate forces an arbitrarily small net loss on the
entire late part of each sufficiently large box. We distinguish the
effect of the far wall by itself from its contribution when the other
wall is also available.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
open Mirror WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def near := nearLoss M.data.lattice M.data.periods 1 M.probe

def far (b : ℕ × ℕ) (i : ℕ) : ℝ := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  let B := displaced C N m 1
  have := C.probability
  exact wallLoss (productLaw l C.haar) (density (action G.val l (C.beta N m))) (density_pos _)
    B (A ∪ B) (insertionDelta M.data.lattice N m 1 i M.probe)

def remoteSignal := remoteVariance M.data.lattice M.data.periods 1 M.probe

theorem loss_balance (b : ℕ × ℕ) (i : ℕ) :
    M.near b i - M.far b i = M.reading b i - M.reading b (i+1) := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  let B := displaced C N m 1
  have := C.probability
  have := C.invariantHaar
  let μ := productLaw l C.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let D := density (action G.val l (C.beta N m))
  let y := insertionDelta M.data.lattice N m 1 i M.probe
  let V := wallVariance μ D (density_pos _)
  let L := wallLoss μ D (density_pos _)
  rw [reading,measured_add M.data.lattice M.data.periods 1 i 1 M.probe_future b]
  change L A (A ∪ B) y - L B (A ∪ B) y = V A y - V B y
  unfold L V
  rw [wallLoss_eq μ _ _ subset_union_left,wallLoss_eq μ _ _ subset_union_right]
  ring

theorem near_bounds (b : ℕ × ℕ) (i : ℕ) :
    0 ≤ M.near b i ∧ M.near b i ≤ M.reading b i := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let l := M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2
  let μ := productLaw l M.run.family.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  exact ⟨wallLoss_nonneg μ _ _ _ _ _,wallLoss_le μ _ _ subset_union_left _⟩

theorem far_bounds (b : ℕ × ℕ) (i : ℕ) :
    0 ≤ M.far b i ∧ M.far b i ≤ M.reading b (i+1) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let l := M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2
  let μ := productLaw l M.run.family.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  exact ⟨wallLoss_nonneg μ _ _ _ _ _,by linarith only [M.loss_balance b i,(M.near_bounds b i).2]⟩

theorem nonnegative (b : ℕ × ℕ) (i : ℕ) : 0 ≤ M.reading b i :=
  (M.near_bounds b i).1.trans (M.near_bounds b i).2

theorem sampleSignal_limit :
    Tendsto (fun i : ℕ => secondDiff M.samplesAt (2*i)) atTop (𝓝 0) :=
  (second_limit M.samples_limit).comp (tendsto_atTop_mono (f:=id)
    (fun n => show n ≤ 2*n by omega) tendsto_id)

theorem loss_limit (i : ℕ) :
    Tendsto (fun b => M.near b i - M.far b i) latticeLimit
      (𝓝 (secondDiff M.samplesAt (2*i) - secondDiff M.samplesAt (2*(i+1)))) := by
  simp only [M.loss_balance]
  exact (M.reading_limit i).sub (M.reading_limit _)

/-- Send the cutoff to infinity first, the physical period next, and
the distance of the local probe last. -/
def lateBoxes := (atTop : Filter ℕ).curry latticeLimit

instance : lateBoxes.NeBot := by
  refine ⟨fun h => ?_⟩
  have b : ∀ᶠ _ in lateBoxes, False := by rw [h]; simp
  exact ((eventually_curry_iff.mp b).exists.choose_spec).exists.choose_spec

def signal (x : ℕ × ℕ × ℕ) := M.reading x.2 x.1

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.loss_balance
