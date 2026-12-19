import math.CompleteReadouts
import physics.TestExtension
import math.ObservedTests
import physics.WeightedOmission

namespace Theory.CompleteReadouts
noncomputable section
open Set ModelOperations StateCount QuantumTheory Axioms

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {A : Operations V} {B : Operations W} {R : Operations Z} {a b : ℕ}

/-- A laboratory readout adds the ability to group recorded events to
a normalized mathematical coupling of the two coordinate tables. -/
structure Joint (X : Complete A a) (Y : Complete B b) (R : Operations Z)
    extends Coupling X Y R where
  record : ∀ i j, A3 R (table i j)

variable (X : Complete A a) (Y : Complete B b) (J : Joint X Y R)

theorem product {n : ℕ} (order : Fin n ≃ Fin a × Fin b) :
    ∃ Q : Complete R n, ∀ i (z : R.states),
      Q.p i z.val = J.E.both z (order i).1 (order i).2 := by
  apply assemble X Y J.toCoupling order
  intro t
  obtain ⟨p,hp,read⟩ := J.record t.1 t.2
    (fun k => if k = (true,true) then 1 else 0) (by intro; split <;> simp)
  refine ⟨p,hp,fun z => ?_⟩
  rw [read _ z.property,← J.both]
  simp

variable {F : ℕ → StateCount.System} (O : Family F)

/-- Retain the restricted tests so that another omission refers to
the same readout as the first, including for nondeterministic inputs. -/
theorem omit_first (rem : TestExtension.Subspaces O) {k : ℕ} (hk : 1 ≤ k)
    (Q : Complete (O (k+1)) (k+1)) :
    ∃ j, OmissionFace (O k) (O (k+1)) (Q.p 0) j ∧ A17 (O k) (O (k+1)) j ∧
      A18 (O k) (O (k+1)) j ∧ A19 (O k) (O (k+1)) j ∧
      ∃ U : Complete (O k) k, ∀ i y, y ∈ (O k).states → U.p i y = Q.p i.succ (j y) := by
  obtain ⟨j,h15,h16,h17,h18⟩ :=
    rem k hk Q.x Q.p Q.state Q.test Q.exact_on Q.total
  exact ⟨j,h15,h16,h17,h18,restrict O Q j h15.2 h16⟩

/-- A3 on the cells of a coupling when a bit is appended to a register. -/
def Append (bit : Complete (O 2) 2) : Prop :=
  ∀ n, ∀ Q : Complete (O (ManyTables.size n)) (ManyTables.size n),
    Nonempty (Joint Q bit (O (ManyTables.size (n+1))))

theorem registers (bit : Complete (O 2) 2) (joint : Append O bit) (n : ℕ) :
    Nonempty (Complete (O (ManyTables.size n)) (ManyTables.size n)) := by
  induction n with
  | zero => exact ⟨bit⟩
  | succ n ih =>
    obtain ⟨Q⟩ := ih
    obtain ⟨J⟩ := joint n Q
    obtain ⟨P,_⟩ := product Q bit J finProdFinEquiv.symm
    exact ⟨P⟩

theorem all_sizes (rem : MeasurementMixtures.Faces O) (bit : Complete (O 2) 2)
    (joint : Append O bit) (k : ℕ) (hk : 1 ≤ k) : Nonempty (Complete (O k) k) := by
  refine of_unbounded O (fun i => ⟨ManyTables.size i,
    (Nat.le_succ i).trans (i+1).lt_two_pow_self.le,registers O bit joint i⟩) ?_ k hk
  intro m hm Q
  obtain ⟨j,face⟩ := rem m hm Q.x Q.p Q.state Q.test Q.exact_on Q.total
  obtain ⟨U,_⟩ := restrict O Q j face.identify.2 face.restrictTest
  exact ⟨U⟩

/-- The omitted outcome has a witness. In particular the degenerate
zero test on an identity inclusion cannot supply this OmissionFace instance. -/
theorem witnessed (rem : MeasurementMixtures.Faces O) (bit : Complete (O 2) 2)
    (joint : Append O bit) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ (O (k+1)).effects, ∃ j, OmissionFace (O k) (O (k+1)) p j ∧
      ∃ x ∈ (O (k+1)).states, p x = 1 := by
  obtain ⟨Q⟩ := all_sizes O rem bit joint (k+1) (Nat.succ_pos k)
  obtain ⟨j,face⟩ := rem k hk Q.x Q.p Q.state Q.test Q.exact_on Q.total
  exact ⟨Q.p 0,Q.test 0,j,face.identify,Q.x 0,Q.state 0,by simp [Q.exact_on]⟩

open Laboratory Reconstruction
variable {T : Tomography F} {L : Labs T} (D : Dynamics L)

/-- The family of proper weighted faces used in state counting. -/
def faces (rem : MeasurementMixtures.Faces (observed D)) (bit : Complete (observed D 2) 2)
    (joint : Append (observed D) bit) (k : ℕ) (hk : 1 ≤ k) :
    ProperFace (F k) (F (k+1)) := by
  classical
  apply Classical.choice
  obtain ⟨p,hp,j,h15,x,hx,yes⟩ := witnessed (observed D) rem bit joint k hk
  exact ⟨WeightedOmission.proper (u := (L.tests k).weight) (v := (L.tests (k+1)).weight)
    rfl rfl h15 hp ⟨x,hx.1,zero_lt_one.trans_eq yes.symm⟩⟩
end
end Theory.CompleteReadouts
