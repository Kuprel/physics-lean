import math.BinaryExperiments
import physics.Axioms

/-!
# The two-test assumptions in binary probability theory

All five clauses hold for the entire set of binary tables.
The counterexamples below have nonnegative cells and unit total.
Some lose a marginal, a conditional distribution, a limit point,
or the ability to observe a label.
-/
namespace Theory.Axioms
open StateFromTests BinaryExperiments Set

variable {S B J T U : Type*} {E : Experiment S B J T U}
  {n : ℕ} {tests : Fin n → U}

theorem BitCoordinates.of_separation [Nontrivial B]
    (sep : ∀ x y, (∀ i, E.bit x (tests i) = E.bit y (tests i)) → x = y) :
    BitCoordinates E tests := ⟨fun x y h => sep x y (congrFun h), inferInstance⟩

theorem A6.of_compact [TopologicalSpace B] [CompactSpace B]
    (c : ∀ i, Continuous fun b => E.bit b (tests i)) : A6 E tests :=
  (isCompact_range (show Continuous (coords E tests) from continuous_pi c)).isClosed.isSeqClosed

theorem A6.of_finite [Finite B] : A6 E tests :=
  (finite_range _).isClosed.isSeqClosed

theorem A11.of_joint (sep : Function.Injective E.both) : A11 E :=
  fun _ _ _ _ h => sep h

theorem binary_model :
    A9 binary ∧ ConditionalStates binary ∧ BitCoordinates binary probe ∧ A6 binary probe ∧ A11 binary := by
  refine ⟨fun x y => ⟨product x y,rfl,rfl⟩,?_,⟨separated,?_⟩,?_,?_⟩
  · intro z e
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := conditional hp z.yes
      exact ⟨q,fun _ => hq⟩
    · intro hp
      obtain ⟨q,hq⟩ := conditional (sub_pos.mpr hp) z.no
      exact ⟨q,fun _ => hq⟩
  · exact ⟨low,high,fun h => zero_ne_one (congrArg Subtype.val h)⟩
  · exact A6.of_compact (fun _ => continuous_subtype_val)
  · exact fun z w l r h => table_ext z w (congrFun l ()) (congrFun r ())
      (congrFun (congrFun h ()) ())

theorem diagonal_missing_pair :
    ¬ A9 (paired (id : Probability → Probability) id id id) := by
  intro h
  obtain ⟨z,hz,hz'⟩ := h low high
  exact zero_ne_one (congrArg Subtype.val (hz.symm.trans hz'))

theorem conditional_missing : A9 locked ∧ ¬ ConditionalStates locked := by
  refine ⟨fun x y => ⟨(),by cases x; rfl,by cases y; rfl⟩,?_⟩
  intro h
  obtain ⟨u,hu⟩ := (h () ()).1 (by norm_num [locked])
  have := hu ()
  norm_num [locked] at this

theorem insufficient_tests :
    ¬ A4 (paired (fun _ : Bool => ()) id (fun _ => low) (fun _ => half)) probe :=
  fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

theorem singleton_separates : A4 locked probe ∧ ¬ BitCoordinates locked probe := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
  rintro ⟨_,⟨x,y,h⟩⟩
  exact h (Subsingleton.elim _ _)

theorem limit_missing : BitCoordinates punctured probe ∧ ¬ A6 punctured probe := by
  refine ⟨⟨fun _ _ h => Subtype.ext (congrFun h 0),?_⟩,fun h => missing_limit h.isClosed⟩
  let x : Punctured := ⟨1/2,by norm_num,by norm_num⟩
  let y : Punctured := ⟨1,by norm_num,by norm_num⟩
  exact ⟨x,y,fun h => (by norm_num : (1:ℝ)/2 ≠ 1) (congrArg Subtype.val h)⟩

theorem hidden_label :
    ¬ A11 (paired (fun _ : Bool => ()) (fun _ => ()) (fun _ => low) (fun _ => high)) :=
  fun h => Bool.false_ne_true (h false true rfl rfl rfl)

end Theory.Axioms
