import math.LocalTableActions
import math.JointTableSupport
import math.IdleRegisters

namespace Theory.LocalTableActions
noncomputable section
open ModelOperations StateCount ManyTables Products
open scoped TensorProduct

variable {F : ℕ → StateCount.System} (T R : Tables F) (O : QuantumTheory.Family F)
local notation "V" => StateCount.System.Space (F 2)
local notation "W" => StateCount.System.Space (F 4)

/-- A reversible change on the first bit with the second bit idle. -/
def First : Prop := Spectator.Idle T 0 (O 2) (O 4)

theorem idle (base : First T O) {g : Module.End ℝ V} (hg : g ∈ (O 2).changes) :
    ∃ f ∈ (O 4).changes, ∀ z, table T (f z) = TensorProduct.map g LinearMap.id (table T z) :=
  base g hg

def RightIdle : Prop :=
  ∀ h ∈ (O 2).changes, ∃ f ∈ (O 4).changes, ∀ z,
    table T (f z) = TensorProduct.map LinearMap.id h (table T z)

theorem reversed_idle (rev : Reversed T R) (base : First R O) : RightIdle T O := by
  intro h hh
  obtain ⟨f,hf,H⟩ := idle R O base hh
  refine ⟨f,hf,fun z => ?_⟩
  have e := H z
  rw [rev,rev] at e
  rw [← flip,e.symm]
  simp

theorem via_swap (base : First T O) {σ : Module.End ℝ W} (hs : σ ∈ (O 4).changes)
    (swap : ∀ z, table T (σ z) = TensorProduct.comm ℝ V V (table T z)) : RightIdle T O := by
  intro h hh
  obtain ⟨f,hf,H⟩ := idle T O base hh
  refine ⟨σ ∘ₗ f ∘ₗ σ,(O 4).changes.mul_mem hs ((O 4).changes.mul_mem hf hs),fun z => ?_⟩
  simp only [LinearMap.comp_apply,swap,H,flip]

theorem joint (base : First T O) (right : RightIdle T O)
    {g h : Module.End ℝ V} (hg : g ∈ (O 2).changes) (hh : h ∈ (O 2).changes) :
    ∃ f ∈ (O 4).changes, ∀ z, table T (f z) = TensorProduct.map g h (table T z) := by
  obtain ⟨a,ha,A⟩ := idle T O base hg
  obtain ⟨b,hb,B⟩ := right h hh
  refine ⟨a ∘ₗ b,(O 4).changes.mul_mem ha hb,fun z => ?_⟩
  rw [LinearMap.comp_apply,A,B,combine]

theorem characterization : Acts T O ↔ First T O ∧ RightIdle T O := by
  constructor
  · intro acts
    exact ⟨fun g hg => acts g hg 1 (O 2).changes.one_mem,
      fun h hh => acts 1 (O 2).changes.one_mem h hh⟩
  · rintro ⟨first,right⟩ g hg h hh
    exact joint T O first right hg hh

section Coordinates
open PairTables
variable {E G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group G] [Group H] {S : Set E} (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
    (D : PairAction C (lastTable T 0) H) (ρ : G →* (E →L[ℝ] E))

theorem local_changes (base : First T O) (right : RightIdle T O)
    (single : ∀ g, liftChange C hi ρ g ∈ (O 2).changes)
    (physical : ∀ f ∈ (O 4).changes, ∃ k, ∀ z, D.act k z = f z) :
    LocalChanges C (lastTable T 0) hi D ρ := by
  intro g h
  obtain ⟨f,hf,Hf⟩ := joint T O base right (single g) (single h)
  obtain ⟨k,hk⟩ := physical f hf
  exact ⟨k,fun z => by rw [hk]; exact Hf z⟩
end Coordinates
end
end Theory.LocalTableActions
