import math.FaceControls
import physics.RegisterTransport
import physics.TestExtension
import physics.OmissionConditions
import physics.OperationalConsequences

/-!
# Comparing register controls with adjacent omissions

With the usual density matrices, an exact image for a complete readout
determines the smaller unitary family inside the larger one. Actual
controls can still be smaller or larger. A18 and A19 test the two
different inclusions. Each result uses the very same face chart.
-/
namespace Theory.RegisterOmissions
noncomputable section
open Axioms QuantumCone QuantumOperations ModelOperations CompleteReadouts
open RegisterTransport RegisterControls RegisterExtension FaceControls
open ManyTables QuantumSystems QuantumExample QuantumPairExample

variable {k : ℕ} {L : Operations (Space k)} {R : Operations (Space (k+1))}
  {j : Space k →ₗ[ℝ] Space (k+1)}

section Readout
variable (hk : 1 ≤ k) (small : L.states = (family k).states)
  (large : R.states = (family (k+1)).states)
  (Q : Complete (family (k+1)) (k+1)) (face : A16 L R (Q.p 0) j)
include hk small large Q face

theorem canonical_controls : OmitOutcome.Subsystem (family k) (family (k+1)) (Q.p 0) j := by
  unfold A16 at face
  rw [small,large] at face
  exact of_readout hk Q face

theorem faithful : A15 L j := (injective (canonical_controls hk small large Q face)).injOn

theorem extension_iff (eq : R.changes = (family (k+1)).changes) :
    A18 L R j ↔ L.changes ≤ (family k).changes :=
  FaceControls.extend_iff (canonical_controls hk small large Q face) small eq

theorem restriction_iff (eq : R.changes = (family (k+1)).changes) :
    A19 L R j ↔ (family k).changes ≤ L.changes :=
  FaceControls.restrict_iff (canonical_controls hk small large Q face) small eq

/-- With full larger controls, the two change laws together recover
exactly the unitary conjugations on the smaller space. -/
theorem both_iff (eq : R.changes = (family (k+1)).changes) :
    A18 L R j ∧ A19 L R j ↔ L.changes = (family k).changes := by
  rw [extension_iff hk small large Q face eq,restriction_iff hk small large Q face eq,
    le_antisymm_iff]

end Readout

/-- Include only the first three omission clauses. The same map and
both states and tests are used by all the controls at that capacity. -/
theorem geometry (hk : 1 ≤ k) (small : L.states = (family k).states)
    (large : R.states = (family (k+1)).states) (tests : L.effects = (family k).effects)
    (Q : Complete (family (k+1)) (k+1)) :
    ∃ j, OmissionFace L R (Q.p 0) j ∧ A17 L R j := by
  obtain ⟨i,h⟩ := PerfectReadout.all_measurements k hk Q.x Q.p
    Q.state Q.test Q.exact_on Q.total
  have face : A16 L R (Q.p 0) i := by unfold A16; rw [small,large]; exact h.face
  refine ⟨i,⟨(injective h).injOn,face⟩,face.restrict_tests ?_⟩
  intro g hg
  rw [tests]
  rw [small] at hg
  exact hg

/-- Even a different embedding of an arbitrary complete readout in
the three-level laboratory cannot repair restriction to the bit. -/
theorem bit_obstruction (S : Set RegisterLaw) (Q : Complete (family 3) 3)
    (i : Space 2 →ₗ[ℝ] Space 3)
    (face : A16 (exampleLab S 2) (exampleLab S 3) (Q.p 0) i) :
    A15 (exampleLab S 2) i ∧ A17 (exampleLab S 2) (exampleLab S 3) i ∧
    A18 (exampleLab S 2) (exampleLab S 3) i ∧ ¬ A19 (exampleLab S 2) (exampleLab S 3) i := by
  exact ⟨faithful (L := exampleLab S 2) (R := exampleLab S 3) (by decide) rfl rfl Q face,face.restrict_tests (fun _ h => h),
    (extension_iff (L := exampleLab S 2) (R := exampleLab S 3) (by decide) rfl rfl Q face rfl).mpr fun _ h => h.1,
    fun h => FixedObservables.bit_proper ((restriction_iff (L := exampleLab S 2) (R := exampleLab S 3) (by decide) rfl rfl Q face rfl).mp h)⟩

theorem pair_restriction_iff (S : Set RegisterLaw) (Q : Complete (family 5) 5)
    (i : Space 4 →ₗ[ℝ] Space 5)
    (face : A16 (exampleLab S 4) (exampleLab S 5) (Q.p 0) i) :
    A19 (exampleLab S 4) (exampleLab S 5) i ↔ S = ∅ := by
  rw [restriction_iff (L := exampleLab S 4) (R := exampleLab S 5) (by decide) rfl rfl Q face rfl,
    ← pair_full_iff]
  exact ⟨fun h => le_antisymm (fun _ h => h.1) h,fun h => h.ge⟩

theorem no_subspaces (S : Set RegisterLaw) : ¬ TestExtension.Subspaces (exampleLab S) := by
  intro sub
  let Q := basisReadout 3
  obtain ⟨j,face,_,_,res⟩ := sub 2 (by decide) Q.x Q.p Q.state Q.test Q.exact_on Q.total
  exact (bit_obstruction S Q j face.2).2.2.2 res

theorem no_finite (S : Set RegisterLaw) : ¬ A19.finite (exampleLab S) := by
  intro h
  let Q := basisReadout 3
  obtain ⟨j,face,_⟩ := geometry (L := exampleLab S 2) (R := exampleLab S 3)
    (by decide) rfl rfl rfl Q
  obtain ⟨_,_,ext,bad⟩ := bit_obstruction S Q j face.2
  exact bad (A19.one_step h 2 (by decide) _ _ face ext)

/-- A missing unitary at a single width forces failure of restriction
from the next capacity, even when extension is available there. -/
theorem limited_obstruction (w : ℕ) :
    let d := size (w+1)
    let O := RegisterWidths.limitedAt w
    ∀ Q : Complete (family (d+1)) (d+1), ∀ i : Space d →ₗ[ℝ] Space (d+1),
    A16 (O d) (O (d+1)) (Q.p 0) i →
      A18 (O d) (O (d+1)) i ∧ ¬ A19 (O d) (O (d+1)) i := by
  intro d O Q i face
  have hk : 1 ≤ d := Nat.pow_pos (by decide)
  have small : (O d).states = (family d).states := (RegisterWidths.sub w d).1
  have large : O (d+1) = family (d+1) := RegisterWidths.elsewhere w (Nat.succ_ne_self d)
  have st := congrArg Operations.states large
  have eq := congrArg Operations.changes large
  refine ⟨(extension_iff hk small st Q face eq).mpr (RegisterWidths.sub w d).2.2,fun h => ?_⟩
  have sub := (restriction_iff hk small st Q face eq).mp h
  unfold O d at sub
  rw [RegisterWidths.here] at sub
  exact limited_proper w sub

/-- The laboratory with an extra transpose has the reverse defect.
This applies at every capacity of at least two levels. -/
theorem extra_obstruction (hk : 2 ≤ k) (Q : Complete (family (k+1)) (k+1))
    (face : A16 (extraAt k k) (extraAt k (k+1)) (Q.p 0) j) :
    ¬ A18 (extraAt k k) (extraAt k (k+1)) j ∧ A19 (extraAt k k) (extraAt k (k+1)) j := by
  have big : extraAt k (k+1) = family (k+1) := ite_eq_right (Nat.succ_ne_self k)
  have atK : extraAt k k = unrestricted k := ite_eq_left rfl
  rw [big,atK] at face ⊢
  have model := of_readout (by omega) Q face
  let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  refine ⟨fun h => ?_,restricts_of_le (L := unrestricted k) model rfl
    (fun _ hg => (family k).onto _ hg) le_rfl⟩
  exact transpose_not_turn _ (upper (L := unrestricted k) (R := family (k+1))
    model rfl le_rfl h (transpose_allowed _))

end
end Theory.RegisterOmissions
