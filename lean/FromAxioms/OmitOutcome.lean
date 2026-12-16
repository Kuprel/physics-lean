import FromAxioms.QuantumTheory

/-!
# One omitted outcome at a time

A complete measurement is described by a list of tests and a list of
preparations which it distinguishes perfectly. The subspace axiom
concerns one excluded answer, with the same identification for states,
tests and reversible changes. The axiom does not mention matrices.
-/
namespace FromAxioms.OmitOutcome
open Matrix StateCount QuantumTheory ModelOperations SelectedLevels LevelFace
open StateAutomorphisms StateEffects KadisonWigner
open scoped ComplexOrder
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

structure Subsystem (O : Operations V) (R : Operations W)
    (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W) : Prop where
  faithful : Set.InjOn j O.states
  face : ⇑j '' O.states = {x ∈ R.states | p x = 0}
  extend : ∀ g ∈ O.changes, ∃ f ∈ R.changes, ∀ x ∈ O.states, f (j x) = j (g x)
  restrict : ∀ f ∈ R.changes, ⇑f '' (⇑j '' O.states) = ⇑j '' O.states →
    ∃ g ∈ O.changes, ∀ x ∈ O.states, f (j x) = j (g x)
  extendTest : ∀ g ∈ O.effects, ∃ f ∈ R.effects, ∀ x ∈ O.states, f (j x) = g x
  restrictTest : ∀ f ∈ R.effects, ∃ g ∈ O.effects, ∀ x ∈ O.states, f (j x) = g x

variable {F : ℕ → StateCount.System} (O : Family F)

def FullSubspaces : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (O (k+1)).states) → (∀ i, p i ∈ (O (k+1)).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (O (k+1)).states, ∑ i, p i y = 1) →
    ∃ j, Subsystem (O k) (O (k+1)) (p 0) j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

def keep (d : ι ≃ Fin (k+1)) : Fin k ↪ ι :=
  ⟨fun i => d.symm i.succ,fun _ _ h => Fin.succ_injective _ (d.symm.injective h)⟩

theorem lost (d : ι ≃ Fin (k+1)) (X : Matrix ι ι ℂ) :
    (X * outside (keep d)).trace = X (d.symm 0) (d.symm 0) := by
  let e := keep d
  have hb : (block e X).trace = ∑ i : Fin k, X (d.symm i.succ) (d.symm i.succ) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [block_apply,inclusion,mul_apply,e,keep]
    rfl
  have he : (X * padN e 1).trace = (block e X).trace := by
    rw [pad_apply,block_apply,Matrix.mul_one,← Matrix.mul_assoc,trace_mul_cycle,
      Matrix.mul_assoc]
  have ht : X.trace = ∑ i, X (d.symm i) (d.symm i) :=
    (d.symm.sum_comp (fun i => X i i)).symm
  change (X * (1 - padN e 1)).trace = _
  rw [mul_sub,mul_one,trace_sub,he,hb,ht,Fin.sum_univ_succ,add_sub_cancel_right]

theorem step (h : FullSubspaces O) (hk : 1 ≤ k) (d : ι ≃ Fin (k+1))
    {C : (F (k+1)).Space →ₗ[ℝ] Matrix ι ι ℂ} (hc : Identifies (O (k+1)) C) :
    Reconstructed O k := by
  have hb (i : Fin (k+1)) : basisP (d.symm i) ∈ densities ι := ketbra_mem (by simp)
  choose x hx ex using fun i => hc.states.surjOn (hb i)
  choose p hp ep using fun i => hc.test _ ⟨(hb i).1,complement_density (hb i)⟩
  have hr (i) (y) (hy : y ∈ (O (k+1)).states) :
      p i y = (C y (d.symm i) (d.symm i)).re := by
    rw [ep i y hy]
    change (basisP _ * C y).trace.re = _
    rw [basisP_eq,trace_single_mul,one_smul]
  have ha (i j) : p i (x j) = if i = j then 1 else 0 := by
    rw [hr _ _ (hx j),ex j]
    simp [basisP_eq,Matrix.single_apply,d.symm.injective.eq_iff,eq_comm]
    split <;> simp
  have hs (y) (hy : y ∈ (O (k+1)).states) : ∑ i, p i y = 1 := by
    simp only [hr _ y hy,← Complex.re_sum]
    rw [d.symm.sum_comp (fun i => C y i i)]
    exact congrArg Complex.re (hc.states.mapsTo hy).2
  obtain ⟨j,hj⟩ := h k hk x p hx hp ha hs
  refine ⟨_,identify hc (e := keep d) (j := j)
    ⟨hj.faithful,?_,hj.extend,hj.restrict,hj.extendTest,hj.restrictTest⟩⟩
  rw [hj.face]
  ext y
  simp only [Set.mem_ofPred_eq,lost]
  refine and_congr_right fun hy => ?_
  rw [hr _ y hy]
  have h0 := (Complex.nonneg_iff.mp ((hc.states.mapsTo hy).1.diag_nonneg
    (i := d.symm 0))).2
  exact ⟨fun h' => Complex.ext h' h0.symm,fun h' => congrArg Complex.re h'⟩

theorem descend (h : FullSubspaces O) {N m : ℕ} (hn : 1 ≤ N) (hm : N ≤ m)
    (hr : Reconstructed O m) : Reconstructed O N := by
  induction m, hm using Nat.le_induction with
  | base => exact hr
  | succ m hm ih =>
    obtain ⟨C,hC⟩ := hr
    exact ih (step O h (hn.trans hm) (Equiv.refl _) hC)

theorem from_larger (h : FullSubspaces O) {N m : ℕ} (hn : 1 ≤ N) (hm : N < m)
    (d : ι ≃ Fin m) {C : (F m).Space →ₗ[ℝ] Matrix ι ι ℂ} (hc : Identifies (O m) C) :
    Reconstructed O N := by
  cases m with
  | zero => omega
  | succ m => exact descend O h hn (by omega : N ≤ m) (step O h (by omega) d hc)

end
end FromAxioms.OmitOutcome
