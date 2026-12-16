import FromAxioms.ReconstructionInputs
import FromAxioms.WeightedOmission

/-!
# Complete readouts before the dimension count

Tensor an existing readout with a bit. A4 prepares each deterministic
input pair. A5 supplies the sum over the retained outcomes, and A6 makes
each joint yes event a test. Omit outcomes using A15 and restrict the
other tests by A16. Each omitted test can fire with probability one.
-/
namespace FromAxioms.CompleteReadouts
noncomputable section
open Set ModelOperations StateCount QuantumTheory SourceNode

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {A : Operations V} {B : Operations W} {R : Operations Z} {a b : ℕ}

structure Complete (O : Operations V) (n : ℕ) where
  x : Fin n → V
  p : Fin n → Module.Dual ℝ V
  state : ∀ i, x i ∈ O.states
  test : ∀ i, p i ∈ O.effects
  exact_on : ∀ i j, p i (x j) = if i = j then 1 else 0
  total : ∀ y ∈ O.states, ∑ i, p i y = 1

/-- Index the two apparatuses by the binary questions making up their
readouts. The cell (true,true) records the joint yes probability. -/
structure Joint (X : Complete A a) (Y : Complete B b) (R : Operations Z) where
  E : StateFromTests.Experiment A.states B.states R.states (Fin a) (Fin b)
  left : ∀ x i, E.read x i = X.p i x.val
  right : ∀ y j, E.bit y j = Y.p j y.val
  table : Fin a → Fin b → Z →ₗ[ℝ] Matrix WeightedTables.Outcome WeightedTables.Outcome ℂ
  both : ∀ z i j, (table i j z.val (true,true) (true,true)).re = E.both z i j
  prepare : A4 E
  retain : A5 E
  record : ∀ i j, A6 R (table i j)

variable (X : Complete A a) (Y : Complete B b) (J : Joint X Y R)

theorem row (z : R.states) (i : Fin a) :
    ∑ j, J.E.both z i j = J.E.read (J.E.left z) i := by
  rcases (J.E.probLeft (J.E.left z) i).1.eq_or_lt with h|h
  · have zero (j) : J.E.both z i j = 0 :=
      ((J.E.yes z i j).2.trans_eq h.symm).antisymm (J.E.yes z i j).1
    simp [zero,h.symm]
  obtain ⟨y,hy⟩ := (J.retain z i).1 h
  simp only [hy,J.right,← Finset.mul_sum,Y.total _ y.property,mul_one]

theorem normalized (z : R.states) : ∑ t : Fin a × Fin b, J.E.both z t.1 t.2 = 1 := by
  simp only [Fintype.sum_prod_type,row X Y J,J.left]
  exact X.total _ (J.E.left z).property

theorem deterministic (t : Fin a × Fin b) :
    ∃ z : R.states, ∀ u : Fin a × Fin b, J.E.both z u.1 u.2 = if u = t then 1 else 0 := by
  obtain ⟨z,l,r⟩ := J.prepare ⟨_,X.state t.1⟩ ⟨_,Y.state t.2⟩
  refine ⟨z,fun u => ?_⟩
  obtain ⟨lo,hi⟩ := J.E.yes z u.1 u.2
  obtain ⟨lower,upper⟩ := J.E.no z u.1 u.2
  rw [l,J.left,X.exact_on] at hi
  rw [r,J.right,Y.exact_on] at lower
  rw [l,r,J.left,J.right,X.exact_on,Y.exact_on] at upper
  by_cases h : u.1 = t.1 <;> by_cases k : u.2 = t.2 <;>
    simp only [Prod.ext_iff,h,k,if_true,if_false,and_self,false_and,true_and] at * <;> linarith

theorem product {n : ℕ} (order : Fin n ≃ Fin a × Fin b) :
    ∃ Q : Complete R n, ∀ i (z : R.states),
      Q.p i z.val = J.E.both z (order i).1 (order i).2 := by
  choose x exact_on using deterministic X Y J
  have test (t : Fin a × Fin b) : ∃ p ∈ R.effects, ∀ z : R.states,
      p z.val = J.E.both z t.1 t.2 := by
    obtain ⟨p,hp,read⟩ := J.record t.1 t.2
      (fun k => if k = (true,true) then 1 else 0) (by intro; split <;> simp)
    refine ⟨p,hp,fun z => ?_⟩
    rw [read _ z.property,← J.both]
    simp
  choose p hp read using test
  refine ⟨⟨fun i => (x (order i)).val,fun i => p (order i),
    fun _ => (x _).property,fun _ => hp _,?_,?_⟩,fun i z => read _ z⟩
  · intro i j
    simp only [read,exact_on,order.injective.eq_iff]
  · intro z hz
    let y : R.states := ⟨z,hz⟩
    change ∑ i, p (order i) y.val = 1
    rw [order.sum_comp (fun t => p t y.val)]
    simp only [read]
    exact normalized X Y J y

variable {F : ℕ → StateCount.System} (O : Family F)

/-- Retain the restricted tests so that another omission refers to
the same readout as the first, including for nondeterministic inputs. -/
theorem omit_first (rem : TestExtension.Subspaces O) {k : ℕ} (hk : 1 ≤ k)
    (Q : Complete (O (k+1)) (k+1)) :
    ∃ j, A15 (O k) (O (k+1)) (Q.p 0) j ∧ A16 (O k) (O (k+1)) j ∧
      A17 (O k) (O (k+1)) j ∧ A18 (O k) (O (k+1)) j ∧
      ∃ U : Complete (O k) k, ∀ i y, y ∈ (O k).states → U.p i y = Q.p i.succ (j y) := by
  obtain ⟨j,h15,h16,h17,h18⟩ :=
    rem k hk Q.x Q.p Q.state Q.test Q.exact_on Q.total
  have left (i : Fin k) : ∃ x ∈ (O k).states, j x = Q.x i.succ :=
    h15.2.symm.subset ⟨Q.state _,by rw [Q.exact_on,if_neg (Fin.succ_ne_zero i).symm]⟩
  choose x hx xeq using left
  choose p hp peq using fun i : Fin k => h16 _ (Q.test i.succ)
  refine ⟨j,h15,h16,h17,h18,⟨x,p,hx,hp,?_,?_⟩,fun i y hy => (peq i y hy).symm⟩
  · intro i l
    rw [← peq i _ (hx l),xeq,Q.exact_on]
    simp only [Fin.succ_inj]
  · intro y hy
    obtain ⟨mem,no⟩ := h15.2.subset (mem_image_of_mem _ hy)
    have sum := Q.total _ mem
    rw [Fin.sum_univ_succ,no,zero_add] at sum
    simpa only [fun i => peq i y hy] using sum

/-- Supply the actual A4, A5, A6 experiment when a bit is appended.
Only the readouts on registers of bits are needed for this step. -/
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

theorem all_sizes (rem : TestExtension.Subspaces O) (bit : Complete (O 2) 2)
    (joint : Append O bit) (k : ℕ) (hk : 1 ≤ k) : Nonempty (Complete (O k) k) := by
  have descend (m : ℕ) (hm : k ≤ m) :
      Nonempty (Complete (O m) m) → Nonempty (Complete (O k) k) := by
    induction m,hm using Nat.le_induction with
    | base => exact id
    | succ m hm ih =>
      rintro ⟨Q⟩
      obtain ⟨_,_,_,_,_,P,_⟩ := omit_first O rem (hk.trans hm) Q
      exact ih ⟨P⟩
  have bound : k ≤ ManyTables.size k := (Nat.le_succ k).trans (k+1).lt_two_pow_self.le
  exact descend _ bound (registers O bit joint k)

/-- The omitted outcome has a witness. In particular the degenerate
zero test on an identity inclusion cannot supply this A15 instance. -/
theorem witnessed (rem : TestExtension.Subspaces O) (bit : Complete (O 2) 2)
    (joint : Append O bit) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ (O (k+1)).effects, ∃ j, A15 (O k) (O (k+1)) p j ∧
      ∃ x ∈ (O (k+1)).states, p x = 1 := by
  obtain ⟨Q⟩ := all_sizes O rem bit joint (k+1) (Nat.succ_pos k)
  obtain ⟨j,h15,_⟩ := omit_first O rem hk Q
  exact ⟨Q.p 0,Q.test 0,j,h15,Q.x 0,Q.state 0,by simp [Q.exact_on]⟩

open Laboratory Reconstruction
variable {T : Tomography F} {L : Labs T} (D : Dynamics L)

/-- The family of proper weighted faces used in state counting. -/
def faces (rem : TestExtension.Subspaces (observed D)) (bit : Complete (observed D 2) 2)
    (joint : Append (observed D) bit) (k : ℕ) (hk : 1 ≤ k) :
    ProperFace (F k) (F (k+1)) := by
  classical
  apply Classical.choice
  obtain ⟨p,hp,j,h15,x,hx,yes⟩ := witnessed (observed D) rem bit joint k hk
  exact ⟨WeightedOmission.proper (u := (L.tests k).weight) (v := (L.tests (k+1)).weight)
    rfl rfl h15 hp ⟨x,hx.1,zero_lt_one.trans_eq yes.symm⟩⟩

end
end FromAxioms.CompleteReadouts
