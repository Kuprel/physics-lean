import math.ReconstructionInputs
import math.WeightedOmission

/-!
# Complete readouts before the dimension count

Each deterministic preparation picks out its own outcome, and the
readings sum to one on every state. Their diagonal matrix realizes
any complete readout in the same format as a register measurement.
-/
namespace Theory.CompleteReadouts
noncomputable section
open Set ModelOperations StateCount QuantumTheory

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

/-- Encode the individual readings without assuming a Hilbert-space model. -/
def Complete.readings (Q : Complete A a) : V →ₗ[ℝ] Matrix (Fin a) (Fin a) ℂ where
  toFun x := Matrix.diagonal fun i => (Q.p i x : ℂ)
  map_add' x y := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' r x := by
    ext i j
    by_cases h : i = j <;> simp [h,Complex.real_smul]

@[simp] theorem Complete.diagonal_re (Q : Complete A a) (x : V) (i : Fin a) :
    (Q.readings x i i).re = Q.p i x := by
  simp [Complete.readings]

/-- Index the two apparatuses by the binary questions making up their
readouts. The cell (true,true) records the joint yes probability. -/
structure Coupling (X : Complete A a) (Y : Complete B b) (R : Operations Z) where
  E : StateFromTests.Experiment A.states B.states R.states (Fin a) (Fin b)
  left : ∀ x i, E.read x i = X.p i x.val
  right : ∀ y j, E.bit y j = Y.p j y.val
  table : Fin a → Fin b → Z →ₗ[ℝ] Matrix WeightedTables.Outcome WeightedTables.Outcome ℂ
  both : ∀ z i j, (table i j z.val (true,true) (true,true)).re = E.both z i j
  rows : ∀ (z : R.states) (i : Fin a), ∑ j, E.both z i j = E.read (E.left z) i
  corners : ∀ t : Fin a × Fin b, ∃ z : R.states, ∀ u : Fin a × Fin b,
    E.both z u.1 u.2 = if u = t then 1 else 0

variable (X : Complete A a) (Y : Complete B b) (J : Coupling X Y R)

theorem normalized (z : R.states) : ∑ t : Fin a × Fin b, J.E.both z t.1 t.2 = 1 := by
  simp only [Fintype.sum_prod_type,J.rows,J.left]
  exact X.total _ (J.E.left z).property

/-- The table becomes a complete readout as soon as its individual
cells are tests. The indexing can be any enumeration of the pairs. -/
theorem assemble {n : ℕ} (order : Fin n ≃ Fin a × Fin b)
    (test : ∀ t : Fin a × Fin b, ∃ p ∈ R.effects, ∀ z : R.states,
      p z.val = J.E.both z t.1 t.2) :
    ∃ Q : Complete R n, ∀ i (z : R.states),
      Q.p i z.val = J.E.both z (order i).1 (order i).2 := by
  choose x exact_on using J.corners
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

/-- Restricting a complete readout to an exact zero face drops its first
outcome. Neither injectivity nor a rule about transformations is needed. -/
theorem restrict {k : ℕ} (Q : Complete (O (k+1)) (k+1))
    (j : (F k).Space →ₗ[ℝ] (F (k+1)).Space)
    (image : ⇑j '' (O k).states = {x ∈ (O (k+1)).states | Q.p 0 x = 0})
    (tests : ∀ f ∈ (O (k+1)).effects, ∃ g ∈ (O k).effects, ∀ x ∈ (O k).states, f (j x) = g x) :
    ∃ U : Complete (O k) k, ∀ i y, y ∈ (O k).states → U.p i y = Q.p i.succ (j y) := by
  have left (i : Fin k) : ∃ x ∈ (O k).states, j x = Q.x i.succ :=
    image.symm.subset ⟨Q.state _,by rw [Q.exact_on,ite_eq_right (Fin.succ_ne_zero i).symm]⟩
  choose x hx xeq using left
  choose p hp peq using fun i : Fin k => tests _ (Q.test i.succ)
  refine ⟨⟨x,p,hx,hp,?_,?_⟩,fun i y hy => (peq i y hy).symm⟩
  · intro i l
    rw [← peq i _ (hx l),xeq,Q.exact_on]
    simp only [Fin.succ_inj]
  · intro y hy
    obtain ⟨mem,no⟩ := image.subset (mem_image_of_mem _ hy)
    have sum := Q.total _ mem
    rw [Fin.sum_univ_succ,no,zero_add] at sum
    simpa only [fun i => peq i y hy] using sum

/-- Complete readouts in an unbounded sequence of sizes and a one-step
restriction give complete readouts in every positive size. -/
theorem of_unbounded
    (large : ∀ k, ∃ m, k ≤ m ∧ Nonempty (Complete (O m) m))
    (step : ∀ m, 1 ≤ m → Complete (O (m+1)) (m+1) → Nonempty (Complete (O m) m))
    (k : ℕ) (hk : 1 ≤ k) : Nonempty (Complete (O k) k) := by
  obtain ⟨n,hn,q⟩ := large k
  induction n,hn using Nat.le_induction with
  | base => exact q
  | succ n hn ih => exact ih (step n (hk.trans hn) q.some)
end
end Theory.CompleteReadouts
