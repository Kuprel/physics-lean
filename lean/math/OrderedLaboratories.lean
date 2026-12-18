import math.BitFaces
import math.PartOnePremises

/-!
# Weighted preparations, exact tests and the selected omitted outcome

The two orderings use one apparatus. In particular there is no second
joint-readout premise for the transpose of an already available table.
-/
namespace Theory.OrderedLaboratories
noncomputable section
open Set StateFromTests ModelOperations WeightedTables

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Weighted (K : Set V) (w : Module.Dual ℝ V) : Prop where
  empty : (0 : V) ∈ cone K
  add : ∀ x ∈ cone K, ∀ y ∈ cone K, x + y ∈ cone K
  mul : ∀ x ∈ cone K, ∀ a : ℝ, 0 ≤ a → a • x ∈ cone K
  strict : ∀ x ∈ cone K, x ≠ 0 → 0 < w x
  unit : ∀ x, x ∈ cone K ∧ w x = 1 ↔ x ∈ K

variable {S B J T U : Type*} (E : Experiment S B J T U)
  (O : Operations (Joint T U)) (same : O.states = range (data E))

theorem local_weight (P : S → T → ℝ) (x : Local T) :
    x ∈ cone (range (row ∘ P)) ∧ x none = 1 ↔ x ∈ range (row ∘ P) :=
  normalized (LinearMap.proj none : Module.Dual ℝ (Local T))
    (by rintro _ ⟨s,rfl⟩; rfl)

theorem local_test (P : S → T → ℝ) (valid : ∀ s i, P s i ∈ Icc (0:ℝ) 1)
    {x : Local T} (hx : x ∈ cone (range (row ∘ P))) (e : T) :
    x (some e) ∈ Icc (0:ℝ) (x none) := by
  obtain ⟨r,hr,_,⟨s,rfl⟩,rfl⟩ := hx
  change r * P s e ∈ Icc (0:ℝ) (r * 1)
  exact ⟨mul_nonneg hr (valid s e).1,mul_le_mul_of_nonneg_left (valid s e).2 hr⟩

section Tests
open BitTestLimits
variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup W] [Module ℝ W]
  (R : Operations W) (C : W →ₗ[ℝ] ℝ × X) (K : Set X)

/-- Read a measurement by evaluating the actual effect at every
preparation in its calibrated coordinates. -/
def measured : Set ((X →L[ℝ] ℝ) × ℝ) :=
  {m | ∃ f ∈ R.effects, ∀ x ∈ R.states, f x = m.1 (C x).2 + m.2}
end Tests
end
end Theory.OrderedLaboratories
