import math.IdlePorts
import math.LocalGates

/-!
# Reading the idle bit in either of the last two positions

The second ordering merely reorganizes linear coordinates. In particular
the map interchanging two tensor factors is not presumed to be a device,
or even to preserve the set of correlated preparations. Availability of
an extension in a given ordering is a separate, testable condition.
-/
namespace Theory.IdlePlacement
noncomputable section
open StateCount ManyTables QuantumTheory ModelOperations LocalTableActions
open scoped TensorProduct

inductive Position
  | last
  | previous

variable {F : ℕ → StateCount.System} (T : Tables F) (O : Family F)
local notation "V" => StateCount.System.Space (F 2)

def split (n : ℕ) : (F (size (n+1))).Space ≃ₗ[ℝ] (F (size n)).Space ⊗[ℝ] V :=
  let t := lastTable T n
  LinearEquiv.ofBijective t.table ⟨System.injective _ t.separates,t.onto⟩

/-- Put the penultimate factor on the right. For a pair this is the
ordinary reversal of the table. -/
def previous : (n : ℕ) → (F (size (n+1))).Space ≃ₗ[ℝ] (F (size n)).Space ⊗[ℝ] V
  | 0 => (split T 0).trans (TensorProduct.comm ℝ V V)
  | n+1 =>
    let e := TensorProduct.congr (split T n) (LinearEquiv.refl ℝ V)
    (split T (n+1)).trans ((e.trans (TensorProduct.rightComm ℝ _ V V)).trans e.symm)

def read (n : ℕ) (p : Position) :
    (F (size (n+1))).Space ≃ₗ[ℝ] (F (size n)).Space ⊗[ℝ] V :=
  match p with
  | .last => split T n
  | .previous => previous T n

/-- The physical operation has the same action on the active register
and is the identity on the specified tensor factor. -/
def At (n : ℕ) (p : Position) : Prop :=
  ∀ g ∈ (O (size n)).changes, ∃ f ∈ (O (size (n+1))).changes, ∀ z,
    read T n p (f z) = TensorProduct.map g LinearMap.id (read T n p z)

theorem last_iff (n : ℕ) :
    At T O n .last ↔ Spectator.Idle T n (O (size n)) (O (size (n+1))) := Iff.rfl

theorem previous_iff : At T O 0 .previous ↔ RightIdle T O := by
  have act (g : Module.End ℝ V) (z w : (F 4).Space) :
      read T 0 .previous w = TensorProduct.map g LinearMap.id (read T 0 .previous z) ↔
      table T w = TensorProduct.map LinearMap.id g (table T z) := by
    change TensorProduct.comm ℝ V V (table T w) =
        TensorProduct.map g LinearMap.id (TensorProduct.comm ℝ V V (table T z)) ↔ _
    rw [← (TensorProduct.comm ℝ V V).eq_symm_apply,TensorProduct.comm_symm,LocalTableActions.flip]
  exact forall_congr' fun g => forall_congr' fun _ =>
    exists_congr fun f => and_congr_right fun _ => forall_congr' fun z => act g z (f z)

/-- The full product action at every register width. This is the
property to be constructed from a device on a pair and idle extensions. -/
def PairAccess (b : Sites F) (D : PairFromModel.Changes) (J : PairWigner.Chart) : Prop :=
  ∀ n, 1 ≤ n → LocalExperiments.LocalUse T b n D J (O (size n))

end
end Theory.IdlePlacement
