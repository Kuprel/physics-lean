import FromAxioms.SourceNode
import FromAxioms.JointProducts
import FromAxioms.PairTables

/-!
# Combining two idle extensions on the same pair

An idle extension in each ordering acts on the entire tensor table.
Their composition is a physical control. The dual formula pulls each
local test back along the corresponding change, even on correlated
states. A single ordering suffices if swapping the bits is available.
-/
namespace FromAxioms.LocalTableActions
noncomputable section
open SourceNode ModelOperations StateCount ManyTables Products
open scoped TensorProduct

variable {F : ℕ → StateCount.System} (T R : Tables F) (O : QuantumTheory.Family F)
local notation "V" => StateCount.System.Space (F 2)
local notation "W" => StateCount.System.Space (F 4)

def table : W →ₗ[ℝ] V ⊗[ℝ] V := (lastTable T 0).table

def Reversed : Prop :=
  ∀ x, table R x = TensorProduct.comm ℝ V V (table T x)

theorem flip (g : Module.End ℝ V) (t : V ⊗[ℝ] V) :
    TensorProduct.comm ℝ V V (TensorProduct.map g LinearMap.id (TensorProduct.comm ℝ V V t)) =
      TensorProduct.map LinearMap.id g t := by
  induction t with
  | zero => simp
  | tmul u v => simp
  | add a b ha hb => simp only [map_add,ha,hb]

theorem combine (g h : Module.End ℝ V) (t : V ⊗[ℝ] V) :
    TensorProduct.map g LinearMap.id (TensorProduct.map LinearMap.id h t) =
      TensorProduct.map g h t := by
  induction t with
  | zero => simp
  | tmul u v => simp
  | add a b ha hb => simp only [map_add,ha,hb]

/-- The register index is one less than the number of bits. A13 in
SourceNode starts at n = 1, i.e. a two-bit input. Record separately the
one-bit case needed for local pair actions. -/
def First : Prop := Spectator.Idle T 0 (O 2) (O 4)

theorem all_sizes :
    (∀ n, Spectator.Idle T n (O (size n)) (O (size (n+1)))) ↔
      A13 T O ∧ First T O := by
  constructor
  · exact fun h => ⟨fun n _ => h n,h 0⟩
  · rintro ⟨a13,h⟩ (_|n)
    · exact h
    · exact a13 _ (Nat.succ_pos n)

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

theorem readings (a3 : A3 (O 2)) (base : First T O) (right : RightIdle T O)
    {g h : Module.End ℝ V} (hg : g ∈ (O 2).changes) (hh : h ∈ (O 2).changes) :
    ∃ f ∈ (O 4).changes, ∀ e ∈ (O 2).effects, ∀ d ∈ (O 2).effects,
      e ∘ₗ g ∈ (O 2).effects ∧ d ∘ₗ h ∈ (O 2).effects ∧
      ∀ z, d (slice (table T (f z)) e) = (d ∘ₗ h) (slice (table T z) (e ∘ₗ g)) := by
  obtain ⟨f,hf,H⟩ := joint T O base right hg hh
  refine ⟨f,hf,fun e he d hd => ⟨a3 _ hg _ he,a3 _ hh _ hd,fun z => ?_⟩⟩
  rw [H,JointProducts.slice_map]
  rfl

def Acts : Prop :=
  ∀ g ∈ (O 2).changes, ∀ h ∈ (O 2).changes,
    ∃ f ∈ (O 4).changes, ∀ z, table T (f z) = TensorProduct.map g h (table T z)

theorem characterization : Acts T O ↔ First T O ∧ RightIdle T O := by
  constructor
  · intro acts
    exact ⟨fun g hg => acts g hg 1 (O 2).changes.one_mem,
      fun h hh => acts 1 (O 2).changes.one_mem h hh⟩
  · rintro ⟨first,right⟩ g hg h hh
    exact joint T O first right hg hh

/-- Local tomography fixes the action even on tables which are not products. -/
theorem unique {g h : Module.End ℝ V} {a b : Module.End ℝ W}
    (ha : ∀ z, table T (a z) = TensorProduct.map g h (table T z))
    (hb : ∀ z, table T (b z) = TensorProduct.map g h (table T z)) : a = b :=
  LinearMap.ext fun z => StateCount.System.injective (table T) (lastTable T 0).separates
    ((ha z).trans (hb z).symm)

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
end FromAxioms.LocalTableActions
