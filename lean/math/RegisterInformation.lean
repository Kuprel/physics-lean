import math.RegisterEntropy

/-!
# Information inequalities on arbitrary subsets of a tensor product
-/
namespace Theory.RegisterEntropy
open Matrix Composite Shannon StrongSubadditivity Block
open scoped ComplexOrder
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {ρ : State (Config D)} {s t u : Finset ι}

/-- Strong subadditivity on three disjoint blocks of registers. The state
may be entangled with any number of further registers. -/
theorem three_blocks (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef)
    (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u) :
    profile k ρ (s ∪ (t ∪ u)) + profile k ρ t ≤
      profile k ρ (s ∪ t) + profile k ρ (t ∪ u) := by
  let w := (s ∪ (t ∪ u))ᶜ
  let a := select D s
  let b := select D t
  let c := select D u
  let f := select D w
  have sep : Disjoint (s ∪ (t ∪ u)) w := disjoint_compl_right
  obtain ⟨sw,h⟩ := Finset.disjoint_union_left.mp sep
  obtain ⟨tw,uw⟩ := Finset.disjoint_union_left.mp h
  let bc := b.pair c tu rfl
  let abc := a.pair bc (Finset.disjoint_union_right.mpr ⟨st,su⟩) rfl
  let e := abc.split f sep sup_compl_eq_top
  let σ := reduced ρ e
  have big : profile k ρ (s ∪ (t ∪ u)) = vonNeumann k σ :=
    profile_eq k hp abc f sep sup_compl_eq_top
  have left : profile k ρ (s ∪ t) = vonNeumann k (discardC σ) := by
    rw [profile_at k hp (a.pair b st rfl) (c.pair f uw rfl)
      (by simp [Finset.disjoint_union_left,Finset.disjoint_union_right,su,sw,tu,tw])
      (by rw [Finset.union_assoc, ← Finset.union_assoc t u w,
        ← Finset.union_assoc]; exact sup_compl_eq_top)
      (fun p => e.symm ((p.1.1,p.1.2,p.2.1),p.2.2)) (fun x => e.symm_apply_apply x)]
    congr 1
    ext i j
    simp only [σ, reduced, discardC, ptraceB_apply, submatrix_apply, Fintype.sum_prod_type,
      Equiv.prodAssoc_apply]
  have right : profile k ρ (t ∪ u) = vonNeumann k (ptraceA σ) := by
    rw [profile_at k hp bc (a.pair f sw rfl)
      (by simp [Finset.disjoint_union_left,Finset.disjoint_union_right,st.symm,su.symm,tw,uw])
      (by rw [Finset.union_left_comm, ← Finset.union_assoc]; exact sup_compl_eq_top)
      (fun p => e.symm ((p.2.1,p.1),p.2.2)) (fun x => e.symm_apply_apply x)]
    congr 1
    ext i j
    simp only [σ, reduced, ptraceA_apply, ptraceB_apply, submatrix_apply, Fintype.sum_prod_type]
  have mid : profile k ρ t = vonNeumann k (ptraceB (ptraceA σ)) := by
    rw [profile_at k hp b (c.pair (a.pair f sw rfl) (Finset.disjoint_union_right.mpr
      ⟨su.symm,uw⟩) rfl)
      (by simp [Finset.disjoint_union_right,tu,st.symm,tw])
      (by rw [← Finset.union_assoc, Finset.union_left_comm, ← Finset.union_assoc]
          exact sup_compl_eq_top)
      (fun p => e.symm ((p.2.2.1,p.1,p.2.1),p.2.2.2)) (fun x => e.symm_apply_apply x)]
    congr 1
    ext i j
    simp only [σ, reduced, ptraceA_apply, ptraceB_apply, submatrix_apply, Fintype.sum_prod_type]
  rw [big,mid,left,right]
  exact strong_subadditivity k hk (reduced_positive hp e)

/-- Submodularity is the common language of quantum marginals and cut areas. -/
def Submodular {I : Type} [DecidableEq I] (S : Finset I → ℝ) :=
  ∀ a b, S (a ∪ b) + S (a ∩ b) ≤ S a + S b

theorem profile_submodular (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) :
    Submodular (profile k ρ) := by
  intro a b
  have h := three_blocks (s := a \ b) (t := a ∩ b) (u := b \ a) k hk hp
    (by rw [Finset.disjoint_left]; simp; tauto)
    (by rw [Finset.disjoint_left]; simp; tauto)
    (by rw [Finset.disjoint_left]; simp; tauto)
  rwa [show (a ∩ b) ∪ (b \ a) = b by ext; simp; tauto,
    show a \ b ∪ b = a ∪ b by ext; simp,
    show a \ b ∪ a ∩ b = a by ext; simp; tauto] at h

omit [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)] in
theorem reduced_trace {A B : Type} [Fintype A] [Fintype B]
    (ρ : State (Config D)) (e : Config D ≃ A × B) :
    (reduced ρ e).trace = ρ.trace := by
  rw [reduced,ptraceB_trace]
  exact e.symm.sum_comp (fun i => ρ i i)

theorem profile_empty (k : ℝ) (ht : ρ.trace = 1) : profile k ρ ∅ = 0 := by
  let α := Part D ∅
  let : Unique α := {
    default := fun i => False.elim (Finset.notMem_empty _ i.property)
    uniq := by intro a; funext i; exact False.elim (Finset.notMem_empty _ i.property) }
  let σ := reduced ρ (partition D ∅)
  have tr : σ.trace = 1 := (reduced_trace ρ _).trans ht
  have eq : σ = 1 := by
    ext i j
    rw [Subsingleton.elim j i, Matrix.one_apply_eq]
    simpa only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply,
      show (default : α) = i from Subsingleton.elim _ _] using tr
  change vonNeumann k σ = _
  simp [eq, vonNeumann]

end
end Theory.RegisterEntropy
