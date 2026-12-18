import math.PoleCalibration
import math.PairOmissions
import physics.PairOperators
import physics.JointOutcomes

namespace Theory.PairOmissions
noncomputable section
open Set StateCount CompleteReadouts QuantumTheory ThreeDimensions SwapCnot
open Axioms Turns ModelOperations

variable {F : ℕ → StateCount.System} (O : Family F)

/-- Restriction to the composite face when a change can move the
intermediate three-level face. A21 for two adjacent levels alone only
covers changes stabilizing both. -/
def RestrictsTwice : Prop :=
  ∀ (p : Module.Dual ℝ (F 4).Space) (j : (F 3).Space →ₗ[ℝ] (F 4).Space),
    OmissionFace (O 3) (O 4) p j → A20 (O 3) (O 4) j →
    ∀ (q : Module.Dual ℝ (F 3).Space) (i : (F 2).Space →ₗ[ℝ] (F 3).Space),
    OmissionFace (O 2) (O 3) q i → A20 (O 2) (O 3) i → A21 (O 2) (O 4) (j ∘ₗ i)

local notation "p" => pole 2

/-- Only three measured zero sets are needed. -/
theorem extends_of_cells (rem : TestExtension.Subspaces O) (restrict : RestrictsTwice O)
    {C : (F 4).Space → Pair 2} {S : Set (Pair 2)}
    {G : Set (Module.End ℝ (Pair 2))} (chart : PairExtensions.Presentation (O 4) C G)
    (states : C '' (O 4).states = S) (Q : Complete (O 4) 4)
    (first : ∀ z ∈ (O 4).states, Q.p 0 z = 0 ↔ weight (C z) p p = 0)
    (other : ∀ a, a = p ∨ a = -p → ∃ k : Fin 3, ∀ z ∈ (O 4).states,
      Q.p k.succ z = 0 ↔ weight (C z) a (-p) = 0) :
    Extends S G := by
  obtain ⟨j,h15,_,h17,_,U,read⟩ := omit_first O rem (k := 3) (by decide) Q
  have into : MapsTo j (O 3).states (O 4).states :=
    fun _ hx => (h15.2.subset (mem_image_of_mem _ hx)).1
  have big : C '' (⇑j '' (O 3).states) = never00 S := by
    rw [h15.2]
    ext w
    constructor
    · rintro ⟨z,⟨hz,zero⟩,rfl⟩
      exact ⟨states.subset (mem_image_of_mem _ hz),(first z hz).mp zero⟩
    · rintro ⟨hw,zero⟩
      obtain ⟨z,hz,rfl⟩ := states.symm.subset hw
      exact ⟨z,⟨hz,(first z hz).mpr zero⟩,rfl⟩
  apply PairExtensions.extension (L := O 2) chart into h17 big
  intro a ha
  obtain ⟨k,cell⟩ := other a ha
  obtain ⟨i,k15,_,k17,_⟩ := omit_first O rem (k := 2) (by decide)
    (reorder O U (Equiv.swap 0 k))
  have zero (x) (hx : x ∈ (O 3).states) :
      (reorder O U (Equiv.swap 0 k)).p 0 x = 0 ↔ weight (C (j x)) a (-p) = 0 := by
    change U.p (Equiv.swap 0 k 0) x = 0 ↔ _
    rw [Equiv.swap_apply_left,read k x hx,cell _ (into hx)]
  refine ⟨i,fun _ hx => (k15.2.subset (mem_image_of_mem _ hx)).1,k17,
    restrict _ j h15 h17 _ i k15 k17,?_⟩
  change C '' ((⇑j ∘ ⇑i) '' (O 2).states) = _
  rw [image_comp,k15.2]
  ext w
  constructor
  · rintro ⟨_,⟨x,⟨hx,h⟩,rfl⟩,rfl⟩
    exact ⟨big.subset (mem_image_of_mem _ (mem_image_of_mem _ hx)),(zero x hx).mp h⟩
  · rintro ⟨hw,h⟩
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := big.symm.subset hw
    exact ⟨_,⟨x,⟨hx,(zero x hx).mpr h⟩,rfl⟩,rfl⟩

section Axes
open Laboratory Reconstruction BitCoords PairTables TwoBits PairFromModel
open scoped Matrix.Norms.Elementwise

variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
    (X : Complete (observed D 2) 2) (J : Joint X X (observed D 4))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (cal : UnitOnBase (L.tests 2).weight C)
    (M : PairFaceIsBit C (Laboratory.pair L)) (measured : homog C M.test = X.p 0)
    (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (ball : K '' S = unitBall 2)
    (pole_eq : K M.poleState = p)

include cal measured ball pole_eq in
/-- Match every cell against the actual pole selected by the bit
readout. The reduced bit chart carries the reference for both ports. -/
theorem extension {G : Set (Module.End ℝ (Pair 2))}
    (rem : TestExtension.Subspaces (observed D)) (restrict : RestrictsTwice (observed D))
    (agree : PairRecords.Matches D X J.toCoupling)
    (chart : PairExtensions.Presentation (observed D 4) (pairTriple C (Laboratory.pair L) K) G) :
    Extends (pairStates C (Laboratory.pair L) K) G := by
  let Z := pairTriple C (Laboratory.pair L) K
  have total := CalibratedPair.total D X J.toCoupling C cal (PairRecords.products D X J.toCoupling agree)
  have unit (x) (hx : x ∈ (observed D 4).states) :
      PairTables.total C (Laboratory.pair L) x = 1 := by rw [← total]; exact hx.2
  have base : (observed D 4).states = normalized C (Laboratory.pair L) := by
    change {x ∈ (F 4).cone | (L.tests 4).total x = 1} = _
    rw [total]
    rfl
  obtain ⟨Q,hq⟩ := CompleteReadouts.product X X J (@finProdFinEquiv 2 2).symm
  have cell (i : Fin 4) (j k : Fin 2) (h : (@finProdFinEquiv 2 2).symm i = (j,k))
      (z) (hz : z ∈ (observed D 4).states) :
      Q.p i z = 0 ↔ weight (Z z) (axis j) (axis k) = 0 := by
    have eq := hq i ⟨z,hz⟩
    rw [h,PairRecords.everywhere D X J.toCoupling agree] at eq
    have odds_eq := odds_pairTriple C (Laboratory.pair L) K (unit z hz)
      (yes (axis j)) (yes (axis k))
    rw [odds_yes,pairOdds_apply,axes D X C cal M measured K ball pole_eq,
      axes D X C cal M measured K ball pole_eq] at odds_eq
    have e : Q.p i z = weight (Z z) (axis j) (axis k) / 4 := eq.trans odds_eq.symm
    rw [e,div_eq_zero_iff]
    norm_num
  refine extends_of_cells (observed D) rem restrict chart (by rw [base]; rfl) Q
    (cell 0 0 0 (by decide)) ?_
  rintro a (rfl|rfl)
  · exact ⟨0,cell _ 0 1 (by decide)⟩
  · exact ⟨2,cell _ 1 1 (by decide)⟩
end Axes
end
end Theory.PairOmissions
