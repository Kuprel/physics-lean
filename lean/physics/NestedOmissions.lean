import math.QuantumSections
import math.ReversibleChoice
import physics.RegisterDescent

/-!
# When the finite restriction law is derived

The definition of a chain permits any linear functional at a step.
No positivity or membership in a complete measurement is added here.
Both the unitary family and the full symmetry family admit
direct restriction to the final subspace.
-/
namespace Theory.NestedOmissions
noncomputable section
open QuantumOperations QuantumCone Axioms ModelOperations ControlDescent
open RegisterExtension MatrixInclusions RegisterDescent RegisterLocality

variable {O : QuantumTheory.Family quantumSystem} {k n : ℕ}

/-- In normalized quantum coordinates every link in an abstract
chain is an isometric or conjugate-isometric inclusion. -/
theorem chain (states : DensityStates O) (hk : 1 ≤ k)
    {i : Space k →ₗ[ℝ] Space n} (h : A19.Chain O k n i) : k ≤ n ∧ Inclusion i := by
  induction h with
  | start => exact ⟨le_rfl,identity k⟩
  | @step m i j p _ face _ ih =>
    have hm := hk.trans ih.1
    obtain ⟨inj,image⟩ := face
    unfold A15 at inj
    unfold A16 at image
    rw [states _ hm] at inj image
    rw [states _ (Nat.succ_pos _)] at image
    exact ⟨Nat.le_succ_of_le ih.1,(QuantumSections.inclusion hm inj image).comp ih.2⟩

/-- No extension data are needed once the final image is identified. -/
theorem restrict (states : DensityStates O) (hk : 1 ≤ k)
    {j : Space k →ₗ[ℝ] Space n} (hj : Inclusion j)
    (small : (family k).changes ≤ (O k).changes)
    (large : (O n).changes ≤ (family n).changes) : A19 (O k) (O n) j := by
  intro f hf face
  rw [states _ hk] at face ⊢
  obtain ⟨g,hg,e⟩ := hj.restrict _ (large hf) face
  exact ⟨g,small hg,e⟩

theorem finite_of_exact (states : DensityStates O) (exact : Exact O) : A19.finite O := by
  intro k hk n j h
  obtain ⟨le,hj⟩ := chain states hk h
  exact restrict states hk hj (exact _ hk).ge (exact _ (hk.trans le)).le

theorem finite_of_maximal (states : DensityStates O) (max : Maximal O) : A19.finite O := by
  intro k hk n j h f hf face
  obtain ⟨le,hj⟩ := chain states hk h
  rw [states _ hk] at face ⊢
  obtain ⟨g,hg,e⟩ := ReversibleChoice.restrict_all j hj.injective f
    ((max _ (hk.trans le)).le hf) face
  exact ⟨g,(max _ hk).ge hg,e⟩

/-- One selected omission in each direction, together with
arbitrarily large pure pair experiments, suffices for every finite
chain. The final transformation need not fix intermediate faces. -/
theorem finite_of_selected (states : DensityStates O) (down : SelectedRestrictions O)
    (up : SelectedExtensions O) (pairs : CofinalPairs O) : A19.finite O := by
  rcases two_families states down up pairs with h|h
  · exact finite_of_exact states h
  · exact finite_of_maximal states h

theorem quantum : A19.finite family :=
  finite_of_exact (fun _ _ => rfl) (fun _ _ => rfl)

theorem all_symmetries : A19.finite unrestricted :=
  finite_of_maximal (fun _ _ => rfl) (fun _ _ => rfl)

end
end Theory.NestedOmissions
