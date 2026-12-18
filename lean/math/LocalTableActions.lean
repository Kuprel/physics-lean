import math.OperationalProperties
import math.JointProducts

/-!
# Combining two idle extensions on the same pair

An idle extension in each ordering acts on the entire tensor table.
Their composition is a physical control. The dual formula pulls each
local test back along the corresponding change, even on correlated
states. A single ordering suffices if swapping the bits is available.
-/
namespace Theory.LocalTableActions
noncomputable section
open ModelOperations StateCount ManyTables Products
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

def Acts : Prop :=
  ∀ g ∈ (O 2).changes, ∀ h ∈ (O 2).changes,
    ∃ f ∈ (O 4).changes, ∀ z, table T (f z) = TensorProduct.map g h (table T z)

/-- Local tomography fixes the action even on tables which are not products. -/
theorem unique {g h : Module.End ℝ V} {a b : Module.End ℝ W}
    (ha : ∀ z, table T (a z) = TensorProduct.map g h (table T z))
    (hb : ∀ z, table T (b z) = TensorProduct.map g h (table T z)) : a = b :=
  LinearMap.ext fun z => StateCount.System.injective (table T) (lastTable T 0).separates
    ((ha z).trans (hb z).symm)
end
end Theory.LocalTableActions
