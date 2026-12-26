import math.SingletMinor

/-!
# Sharp colour threshold

For 2k orthonormal modes the squared norm of the alternating vector
is k! times the falling factorial D(D−1)…(D−k+1). This proves
that the stabilization bound for degree-k relations is sharp.
-/
namespace Theory.SingletMinor
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters Equiv
open scoped InnerProductSpace ComplexConjugate Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D k : ℕ} {v : Slots k → H} {a b : Fin k → Fin D} {σ τ : Perm (Fin k)}

def assign (k D : ℕ) : {a : Fin k → Fin D // Function.Injective a} ≃ (Fin k ↪ Fin D) where
  toFun a := ⟨a.val,a.property⟩
  invFun a := ⟨a,a.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem injective_terms (D : ℕ) (v : Slots k → H) :
    vector D v = ∑ a : Fin k ↪ Fin D, ∑ σ, sign σ • component (legs v σ) a := by
  let F (a : Fin k → Fin D) := ∑ σ, sign σ • component (legs v σ) a
  have e : (∑ a : {a : Fin k → Fin D // ¬ Function.Injective a}, F a.val) = 0 := by
    apply Fintype.sum_eq_zero
    intro a
    unfold F
    exact cancel v a.val a.property
  simp only [vector,relation,raw,Finset.smul_sum]
  rw [Finset.sum_comm]
  change ∑ a, F a = _
  rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective F,e,add_zero]
  exact Fintype.sum_equiv (assign k D) _ _ fun _ => rfl

theorem forced (ha : Function.Injective a) (e : Perm (Slots k))
    (col : ∀ i, tag a i = tag b (e i)) (mode : ∀ i, move σ i = move τ (e i)) :
    a = b ∧ σ = τ ∧ e = 1 := by
  have fix (i : Fin k) : e (i,0) = (i,0) := by
    apply (move τ).injective
    rw [← mode]
    simp [move]
  have eq : a = b := by
    funext i
    simpa only [tag,fix] using col (i,0)
  subst b
  have eid : e = 1 := by
    apply Equiv.ext
    intro i
    apply Prod.ext
    · exact (ha (col i)).symm
    exact (congrArg Prod.snd (mode i)).symm
  subst e
  refine ⟨rfl,?_,rfl⟩
  apply Equiv.ext
  intro i
  simpa [move] using congrArg Prod.fst (mode (i,1))

theorem distinct (hv : Orthonormal ℂ v) (ha : Function.Injective a)
    (diff : ¬(a = b ∧ σ = τ)) :
    ⟪component (legs v σ) a,component (legs v τ) b⟫_ℂ = 0 := by
  rw [component_inner]
  apply Fintype.sum_eq_zero
  intro e
  by_cases col : ∀ i, tag a i = tag b (e i)
  · have bad : ¬ ∀ i, move σ i = move τ (e i) := by
      intro h
      obtain ⟨h₁,h₂,_⟩ := forced ha e col h
      exact diff ⟨h₁,h₂⟩
    obtain ⟨i,hi⟩ := not_forall.mp bad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [col,ite_true,propagator,legs,Function.comp_apply,orthonormal_iff_ite.mp hv,ite_eq_right hi]
  obtain ⟨i,hi⟩ := not_forall.mp col
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem diagonal (hv : Orthonormal ℂ v) (σ : Perm (Fin k)) (a : Fin k → Fin D) :
    ⟪component (legs v σ) a,component (legs v σ) a⟫_ℂ = 1 := by
  rw [component_inner,term,contractions,Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)]
  · apply Finset.prod_eq_one
    intro i _
    rw [Equiv.refl_apply,ite_eq_left rfl,propagator,legs,Function.comp_apply,
      orthonormal_iff_ite.mp hv,ite_eq_left rfl]
  intro e _ he
  have h : ¬ ∀ i, i = e i := fun eq => he (Equiv.ext fun i => (eq i).symm)
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  split_ifs
  · rw [propagator,legs,Function.comp_apply,Function.comp_apply,orthonormal_iff_ite.mp hv,
      ite_eq_right ((move σ).injective.ne hi)]
  rfl

theorem exact_norm (D : ℕ) (hv : Orthonormal ℂ v) :
    ‖vector D v‖^2 = (D.descFactorial k:ℝ) * k.factorial := by
  have e (a : Fin k ↪ Fin D) (σ : Perm (Fin k)) :
      ⟪sign σ • component (legs v σ) a,vector D v⟫_ℂ = 1 := by
    rw [injective_terms D v,inner_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [inner_sum,Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
      · rw [inner_smul_left,inner_smul_right,diagonal hv]
        rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [sign,h]
      intro τ _ h
      rw [inner_smul_left,inner_smul_right,distinct hv a.injective (fun hx => h hx.2.symm),
        mul_zero,mul_zero]
    intro b _ h
    rw [inner_sum]
    apply Fintype.sum_eq_zero
    intro τ
    rw [inner_smul_left,inner_smul_right,distinct hv a.injective (fun hx =>
      h (Function.Embedding.ext fun i => (congrFun hx.1 i).symm)),mul_zero,mul_zero]
  apply Complex.ofReal_injective
  have g : ⟪vector D v,vector D v⟫_ℂ = (D.descFactorial k:ℂ) * k.factorial := by
    conv_lhs => lhs; rw [injective_terms]
    simp only [sum_inner,e,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simpa only [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast] using! g

theorem sharp (hv : Orthonormal ℂ v) : vector D v ≠ 0 ↔ k ≤ D := by
  refine ⟨fun h => le_of_not_gt fun h' => h (below h' v),fun h z => ?_⟩
  have p : (0:ℝ) < D.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr h
  have q : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have t := exact_norm D hv
  rw [z,norm_zero,zero_pow (by decide)] at t
  exact (mul_pos p q).ne t

/-- The threshold is attained for every degree, with no constraints on k. -/
theorem attained (k : ℕ) :
    ∃ v : Slots k → EuclideanSpace ℂ (Slots k), ∀ D, vector D v ≠ 0 ↔ k ≤ D :=
  ⟨EuclideanSpace.basisFun (Slots k) ℂ,
    fun _ => sharp (EuclideanSpace.basisFun (Slots k) ℂ).orthonormal⟩

end
end Theory.SingletMinor
