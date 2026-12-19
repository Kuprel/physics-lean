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
intermediate three-level face. A19 for two adjacent levels alone only
covers changes stabilizing both. -/
def RestrictsTwice : Prop :=
  ∀ (p : Module.Dual ℝ (F 4).Space) (j : (F 3).Space →ₗ[ℝ] (F 4).Space),
    OmissionFace (O 3) (O 4) p j → A18 (O 3) (O 4) j →
    ∀ (q : Module.Dual ℝ (F 3).Space) (i : (F 2).Space →ₗ[ℝ] (F 3).Space),
    OmissionFace (O 2) (O 3) q i → A18 (O 2) (O 3) i → A19 (O 2) (O 4) (j ∘ₗ i)

local notation "p" => pole 2

/-- Only the chosen images, extensions at both steps, and restriction
on the composite face are required. The inner test is the pullback of
the original cell, so this condition does not require all tests to
restrict or either map to be injective. -/
def SelectedFaces (Q : Complete (O 4) 4) (cuts : Set (Fin 3)) : Prop :=
  ∃ j, A16 (O 3) (O 4) (Q.p 0) j ∧ A18 (O 3) (O 4) j ∧
    ∀ k ∈ cuts, ∃ i, A16 (O 2) (O 3) (Q.p k.succ ∘ₗ j) i ∧
      A18 (O 2) (O 3) i ∧ A19 (O 2) (O 4) (j ∘ₗ i)

theorem selected_of_subspaces (rem : TestExtension.Subspaces O) (restrict : RestrictsTwice O)
    (Q : Complete (O 4) 4) (cuts : Set (Fin 3)) : SelectedFaces O Q cuts := by
  obtain ⟨j,outer,_,extend,_,U,read⟩ := omit_first O rem (k := 3) (by decide) Q
  refine ⟨j,outer.2,extend,fun k _ => ?_⟩
  obtain ⟨i,inner,_,lift,_⟩ := omit_first O rem (k := 2) (by decide)
    (reorder O U (Equiv.swap 0 k))
  refine ⟨i,?_,lift,restrict _ j outer extend _ i inner lift⟩
  unfold A16
  rw [inner.2]
  apply Set.ext
  intro x
  change (x ∈ (O 3).states ∧ U.p (Equiv.swap 0 k 0) x = 0) ↔
    x ∈ (O 3).states ∧ Q.p k.succ (j x) = 0
  exact and_congr_right fun hx => by rw [Equiv.swap_apply_left,read k x hx]

theorem extends_of_selected {C : (F 4).Space → Pair 2} {S : Set (Pair 2)}
    {G : Set (Module.End ℝ (Pair 2))} (chart : PairExtensions.Presentation (O 4) C G)
    (states : C '' (O 4).states = S) (Q : Complete (O 4) 4)
    {cuts : Set (Fin 3)} (faces : SelectedFaces O Q cuts)
    (first : ∀ z ∈ (O 4).states, Q.p 0 z = 0 ↔ weight (C z) p p = 0)
    (other : ∀ a, a = p ∨ a = -p → ∃ k ∈ cuts, ∀ z ∈ (O 4).states,
      Q.p k.succ z = 0 ↔ weight (C z) a (-p) = 0) :
    Extends S G := by
  obtain ⟨j,outer,extend,inner⟩ := faces
  have into : MapsTo j (O 3).states (O 4).states :=
    fun _ hx => (outer.subset (mem_image_of_mem _ hx)).1
  have big : C '' (⇑j '' (O 3).states) = never00 S := by
    rw [outer]
    exact image_zero (g := Q.p 0) (h := fun z => weight z p p) states first
  apply PairExtensions.extension (L := O 2) chart into extend big
  intro a ha
  obtain ⟨k,hk,cell⟩ := other a ha
  obtain ⟨i,face,lift,restrict⟩ := inner k hk
  refine ⟨i,fun _ hx => (face.subset (mem_image_of_mem _ hx)).1,lift,restrict,?_⟩
  change C '' ((⇑j ∘ ⇑i) '' (O 2).states) = _
  rw [image_comp,face,← image_comp]
  rw [← image_comp] at big
  exact image_zero (g := Q.p k.succ ∘ₗ j) (h := fun z => weight z a (-p)) big
    (fun x hx => cell _ (into hx))

/-- Only three measured zero sets are needed. -/
theorem extends_of_cells (rem : TestExtension.Subspaces O) (restrict : RestrictsTwice O)
    {C : (F 4).Space → Pair 2} {S : Set (Pair 2)}
    {G : Set (Module.End ℝ (Pair 2))} (chart : PairExtensions.Presentation (O 4) C G)
    (states : C '' (O 4).states = S) (Q : Complete (O 4) 4)
    (first : ∀ z ∈ (O 4).states, Q.p 0 z = 0 ↔ weight (C z) p p = 0)
    (other : ∀ a, a = p ∨ a = -p → ∃ k : Fin 3, ∀ z ∈ (O 4).states,
      Q.p k.succ z = 0 ↔ weight (C z) a (-p) = 0) :
    Extends S G := by
  apply extends_of_selected O chart states Q (selected_of_subspaces O rem restrict Q univ) first
  intro a ha
  obtain ⟨k,hk⟩ := other a ha
  exact ⟨k,mem_univ _,hk⟩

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
/-- A single calibrated readout suffices. The face assumptions now
refer only to 00 followed by 01 or 11 on that same readout. -/
theorem extension_of_readout {G : Set (Module.End ℝ (Pair 2))}
    (coupling : Coupling X X (observed D 4))
    (agree : PairRecords.Matches D X coupling)
    (Q : Complete (observed D 4) 4)
    (hq : ∀ i (z : (observed D 4).states), Q.p i z.val =
      coupling.E.both z ((@finProdFinEquiv 2 2).symm i).1 ((@finProdFinEquiv 2 2).symm i).2)
    (faces : SelectedFaces (observed D) Q {0,2})
    (chart : PairExtensions.Presentation (observed D 4) (pairTriple C (Laboratory.pair L) K) G) :
    Extends (pairStates C (Laboratory.pair L) K) G := by
  obtain ⟨base,exact_cell⟩ := cells D X C cal M measured K ball pole_eq coupling agree Q hq
  obtain ⟨first,other⟩ := zero_cells (C := pairTriple C (Laboratory.pair L) K) Q exact_cell
  exact extends_of_selected (observed D) chart (by rw [base]; rfl) Q faces first other

include cal measured ball pole_eq in
/-- Match every cell against the actual pole selected by the bit
readout. The reduced bit chart carries the reference for both ports. -/
theorem extension {G : Set (Module.End ℝ (Pair 2))}
    (rem : TestExtension.Subspaces (observed D)) (restrict : RestrictsTwice (observed D))
    (agree : PairRecords.Matches D X J.toCoupling)
    (chart : PairExtensions.Presentation (observed D 4) (pairTriple C (Laboratory.pair L) K) G) :
    Extends (pairStates C (Laboratory.pair L) K) G := by
  obtain ⟨Q,hq⟩ := CompleteReadouts.product X X J (@finProdFinEquiv 2 2).symm
  exact extension_of_readout D X C cal M measured K ball pole_eq J.toCoupling agree Q hq
    (selected_of_subspaces (observed D) rem restrict Q {0,2}) chart
end Axes
end
end Theory.PairOmissions
