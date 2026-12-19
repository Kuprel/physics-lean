import math.BinaryExperiments
import physics.Axioms

/-!
# The two-test assumptions in binary probability theory

All six clauses hold for the entire set of binary tables.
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

section Independence

/-- Use the same one-question experiment type throughout. For A10 we
test the conditional-state clause on both labels of the binary event. -/
inductive BinaryLaw
  | coordinates | nontrivial | closed | marginals | conditional | tomography

def BinaryLaw.holds {B J : Type} (E : Experiment Unit B J Unit Unit) : BinaryLaw → Prop
  | .coordinates => A4 E probe
  | .nontrivial => A5 B
  | .closed => A6 E probe
  | .marginals => A9 E
  | .conditional => ConditionalStates E
  | .tomography => A11 E

private theorem right_tomography {B J : Type} {E : Experiment Unit B J Unit Unit}
    (sep : A4 E probe) (inj : Function.Injective E.right) : A11 E := by
  intro z w _ h _
  exact inj (sep (funext fun i => congrFun h (probe i)))

private theorem product_condition {B J : Type} (g : J → B) (q : B → Probability) :
    ConditionalStates (paired (fun _ => ()) g (fun _ => low) q) := by
  intro z _
  constructor
  · intro hp
    exact (lt_irrefl (0:ℝ) hp).elim
  · intro _
    exact ⟨g z,fun _ => by simp [paired,product,low]⟩

private theorem ordered_condition : ConditionalStates ordered := by
  intro z e
  constructor
  · intro _
    refine ⟨(z.1,z.1),fun f => ?_⟩
    simp only [ordered]
    ring
  · intro _
    refine ⟨(z.2,z.2),fun f => ?_⟩
    simp only [ordered,id_eq]
    ring

private theorem correlated_failure : ¬ ConditionalStates correlated := by
  intro h
  obtain ⟨u,hu⟩ := (h true ()).1 (by norm_num [correlated])
  have eq := hu ()
  cases u <;> norm_num [correlated,flag,half,low] at eq

/-- Each law can fail by itself. Both state types are inhabited, all
four cells are nonnegative and the test list is fixed and nonempty. -/
theorem independent_binary_laws (omitLaw : BinaryLaw) :
    ∃ (B J : Type) (_ : Nonempty B) (_ : Nonempty J) (E : Experiment Unit B J Unit Unit),
      ∀ law, BinaryLaw.holds E law ↔ law ≠ omitLaw := by
  cases omitLaw with
  | coordinates =>
    have h4 : ¬ A4 ordered probe := by
      intro h
      have eq := h (a₁ := (true,false)) (a₂ := (false,true))
        (by funext i; simp [coords,ordered,add_comm])
      exact Bool.false_ne_true (congrArg Prod.fst eq).symm
    have h5 : A5 (Bool × Bool) := inferInstance
    have h6 : A6 ordered probe := A6.of_finite
    have h9 : A9 ordered := fun _ b => ⟨b,rfl,rfl⟩
    have h10 := ordered_condition
    have h11 : A11 ordered := fun z w _ h k => ordered_ext z w h k
    refine ⟨_,_,inferInstance,inferInstance,ordered,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> assumption
  | nontrivial =>
    let D := paired (fun _ : Unit => ()) id (fun _ => low) (fun _ => high)
    have h4 : A4 D probe := fun _ _ _ => Subsingleton.elim _ _
    have h5 : ¬ A5 Unit := fun ⟨x,y,h⟩ => h (Subsingleton.elim x y)
    have h6 : A6 D probe := A6.of_finite
    have h9 : A9 D := fun _ b => ⟨b,rfl,rfl⟩
    have h10 : ConditionalStates D := product_condition _ _
    have h11 := right_tomography h4 Function.injective_id
    refine ⟨_,_,inferInstance,inferInstance,D,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> assumption
  | closed =>
    have ⟨⟨h4,h5⟩,h6⟩ := limit_missing
    have h9 : A9 punctured := fun _ b => ⟨b,rfl,rfl⟩
    have h10 : ConditionalStates punctured := product_condition _ _
    have h11 := right_tomography h4 Function.injective_id
    let _ := h5
    refine ⟨_,_,inferInstance,inferInstance,punctured,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> first | assumption | simpa using h5
  | marginals =>
    let D := paired (fun _ : Unit => ()) (fun _ => false) (fun _ => low) (flag high)
    have h4 : A4 D probe := fun _ _ h => flag_injective (q := high) zero_lt_one (congrFun h 0)
    have h5 : A5 Bool := inferInstance
    have h6 : A6 D probe := A6.of_finite
    have h9 : ¬ A9 D := by
      intro h
      obtain ⟨z,_,eq⟩ := h () true
      exact Bool.false_ne_true eq
    have h10 : ConditionalStates D := product_condition _ _
    have h11 : A11 D := fun _ _ _ _ _ => Subsingleton.elim _ _
    refine ⟨_,_,inferInstance,inferInstance,D,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> assumption
  | conditional =>
    have h4 : A4 correlated probe :=
      fun _ _ h => flag_injective (q := half) (by norm_num [half]) (congrFun h 0)
    have h5 : A5 Bool := inferInstance
    have h6 : A6 correlated probe := A6.of_finite
    have h9 : A9 correlated := fun _ b => ⟨b,rfl,rfl⟩
    have h10 := correlated_failure
    have h11 := right_tomography h4 Function.injective_id
    refine ⟨_,_,inferInstance,inferInstance,correlated,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> assumption
  | tomography =>
    let D := paired (fun _ : Bool × Bool => ()) Prod.fst (fun _ => low) (flag high)
    have h4 : A4 D probe := fun _ _ h => flag_injective (q := high) zero_lt_one (congrFun h 0)
    have h5 : A5 Bool := inferInstance
    have h6 : A6 D probe := A6.of_finite
    have h9 : A9 D := fun _ b => ⟨(b,false),rfl,rfl⟩
    have h10 : ConditionalStates D := product_condition _ _
    have h11 : ¬ A11 D := fun h => Bool.false_ne_true
      (congrArg Prod.snd (h (false,false) (false,true) rfl rfl rfl))
    refine ⟨_,_,inferInstance,inferInstance,D,?_⟩
    intro law
    cases law <;> simp [BinaryLaw.holds] <;> assumption
end Independence

end Theory.Axioms
