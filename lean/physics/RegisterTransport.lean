import math.FixedObservables
import physics.MatrixControlPaths
import physics.RegisterWidths

/-!
# Closed controls and transport in the register examples

Represent the actual transformations on the same normalized density
matrices used by the experiments. The negative results exclude every
representation with those actions, including disconnected groups.
-/
namespace Theory.RegisterTransport
noncomputable section
open Matrix Axioms QuantumOperations QuantumCone ModelOperations
open RegisterControls FixedObservables StateAutomorphisms
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {ι : Type}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def Closed (O : Operations (Space n)) : Prop :=
  ∃ (H : Type) (_ : Group H) (ρ : H →* (M →L[ℝ] M)), Realizes O ρ ∧ ClosedControls ρ

def Transport (O : Operations (Space n)) : Prop :=
  ∃ (H : Type) (_ : Group H) (ρ : H →* (M →L[ℝ] M)),
    Realizes O ρ ∧ PureTransport ρ (densities (Fin n))

theorem standard_closed (hn : 1 ≤ n) : Closed (family n) :=
  ⟨_,_,_,FixedObservables.full rfl,MatrixControlPaths.closed n hn⟩

theorem of_full {O : Operations (Space n)} (eq : O.changes = (family n).changes) :
    Transport O :=
  ⟨_,_,_,FixedObservables.full eq,MatrixControlPaths.reversible n⟩

theorem fixing_closed (S : Set ι) (x : ι → Space n) (hn : 1 ≤ n) : Closed (fixing S x) :=
  ⟨_,_,_,actual S x,(compact S x hn).isClosed⟩

/-- A13 forces every unitary to be available in a pointwise stabilizer.
Transitivity of an arbitrary subgroup would be a different hypothesis. -/
theorem fixing_iff (S : Set ι) (x : ι → Space n) :
    Transport (fixing S x) ↔ (fixing S x).changes = (family n).changes := by
  refine ⟨?_,of_full⟩
  rintro ⟨H,_,ρ,realize,reach⟩
  apply all_of_motion realize
  intro P hp Q hq
  obtain ⟨⟨_,u,rfl⟩,_,move⟩ := reach P hp Q hq
  exact ⟨u,move⟩

theorem bit_excluded : ¬ Transport bit :=
  fun h => bit_proper ((fixing_iff _ _).mp h).ge

open RegisterLaw

abbrev exampleLab (S : Set RegisterLaw) := lab S left right

theorem closed (S : Set RegisterLaw) (hn : 1 ≤ n) : Closed (exampleLab S n) := by
  unfold exampleLab lab
  split <;> first | apply fixing_closed <;> omega | exact standard_closed hn

/-- No change of the one-bit controls or wider registers is necessary
to compare these examples. -/
theorem pair_full_iff (S : Set RegisterLaw) :
    (exampleLab S 4).changes = (family 4).changes ↔ S = ∅ := by
  constructor
  · intro eq
    have same : exampleLab S = exampleLab ∅ := by
      funext k
      unfold exampleLab lab
      split
      · rfl
      · have empty : (exampleLab ∅ 4).changes = (family 4).changes :=
          le_antisymm (fun _ h => h.1) fun _ h => ⟨h,fun _ hi => False.elim hi⟩
        have e := eq.trans empty.symm
        change fixing S _ = fixing ∅ _
        unfold fixing
        congr 1
      · rfl
    apply Set.eq_empty_of_forall_notMem
    intro i
    apply (pattern S i).mp
    change holds (exampleLab S) i
    rw [same]
    exact (pattern ∅ i).mpr (by simp)
  · rintro rfl
    exact le_antisymm (fun _ h => h.1) fun _ h => ⟨h,fun _ hi => False.elim hi⟩

/-- At capacity two reachability always fails. At capacity four
it fails exactly when at least one register law has been disabled. -/
theorem transport_iff (S : Set RegisterLaw) (n : ℕ) :
    Transport (exampleLab S n) ↔ n ≠ 2 ∧ (n = 4 → S = ∅) := by
  by_cases bit : n = 2
  · subst n
    exact iff_of_false bit_excluded fun h => h.1 rfl
  by_cases pair : n = 4
  · subst n
    simp only [bit,ne_eq,not_false_eq_true,true_and,forall_const]
    exact (fixing_iff _ _).trans (pair_full_iff S)
  refine iff_of_true (of_full ?_) ⟨bit,fun h => absurd h pair⟩
  unfold exampleLab lab
  split <;> first | contradiction | rfl

theorem limited_iff (w n : ℕ) :
    Transport (RegisterWidths.limitedAt w n) ↔ n ≠ ManyTables.size (w+1) := by
  constructor
  · rintro h rfl
    rw [RegisterWidths.here] at h
    exact limited_proper w ((fixing_iff _ _).mp h).ge
  · intro ne
    rw [RegisterWidths.elsewhere _ ne]
    exact of_full rfl

end
end Theory.RegisterTransport
