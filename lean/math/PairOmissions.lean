import math.PairOperators
import math.JointOutcomes

/-!
# The two nested faces used to extend a pair change

Take a complete recorded readout in order 00, 01, 10, 11. Drop 00,
then drop either 01 or 11 on that same three-level face. The face and test
conditions identify both images. Controls extend through both inclusions.
Restriction of a control preserving only the final face is a separate condition.
-/
namespace Theory.PairOmissions
noncomputable section
open Set StateCount CompleteReadouts QuantumTheory ThreeDimensions SwapCnot
open Turns ModelOperations

variable {F : ℕ → StateCount.System} (O : Family F)

def reorder {n : ℕ} (Q : Complete (O n) n) (σ : Equiv.Perm (Fin n)) : Complete (O n) n where
  x i := Q.x (σ i)
  p i := Q.p (σ i)
  state _ := Q.state _
  test _ := Q.test _
  exact_on i j := by simp only [Q.exact_on,σ.injective.eq_iff]
  total x hx := (Equiv.sum_comp σ (fun i => Q.p i x)).trans (Q.total x hx)

/-- Transport an outcome's zero set using only its values on the
measured states. The coordinate map need not be injective. -/
theorem image_zero {X Y : Type*} {S : Set X} {T : Set Y} {f : X → Y}
    {g : X → ℝ} {h : Y → ℝ} (states : f '' S = T)
    (zero : ∀ x ∈ S, g x = 0 ↔ h (f x) = 0) :
    f '' {x ∈ S | g x = 0} = {y ∈ T | h y = 0} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hg⟩,rfl⟩
    exact ⟨states.subset (mem_image_of_mem _ hx),(zero x hx).mp hg⟩
  · rintro ⟨hy,hh⟩
    obtain ⟨x,hx,rfl⟩ := states.symm.subset hy
    exact ⟨x,⟨hx,(zero x hx).mpr hh⟩,rfl⟩

local notation "p" => pole 2

section Axes
open Laboratory Reconstruction BitCoords PairTables TwoBits PairFromModel
open scoped Matrix.Norms.Elementwise

def axis (i : Fin 2) := if i = 0 then p else -p

/-- In the product ordering the first face removes 00. Only two of
the three remaining cells, 01 and 11, occur in the second cut. -/
theorem zero_cells {W : Type*} [AddCommGroup W] [Module ℝ W] {R : Operations W}
    {C : W → Pair 2} (Q : Complete R 4)
    (exact_cell : ∀ (i : Fin 4) (j k : Fin 2), (@finProdFinEquiv 2 2).symm i = (j,k) →
      ∀ z ∈ R.states, Q.p i z = weight (C z) (axis j) (axis k) / 4) :
    (∀ z ∈ R.states, Q.p 0 z = 0 ↔ weight (C z) p p = 0) ∧
    ∀ a, a = p ∨ a = -p → ∃ k ∈ ({0,2} : Set (Fin 3)), ∀ z ∈ R.states,
      Q.p k.succ z = 0 ↔ weight (C z) a (-p) = 0 := by
  have cell (i : Fin 4) (j k : Fin 2) (h : (@finProdFinEquiv 2 2).symm i = (j,k))
      (z) (hz : z ∈ R.states) :
      Q.p i z = 0 ↔ weight (C z) (axis j) (axis k) = 0 := by
    rw [exact_cell i j k h z hz,div_eq_zero_iff]
    norm_num
  refine ⟨cell 0 0 0 (by decide),?_⟩
  rintro a (rfl|rfl)
  · exact ⟨0,by simp,cell _ 0 1 (by decide)⟩
  · exact ⟨2,by simp,cell _ 1 1 (by decide)⟩
end Axes
end
end Theory.PairOmissions
