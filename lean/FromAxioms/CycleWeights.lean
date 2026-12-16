import FromAxioms.PagePairings

/-!
# Signed and unsigned sums over permutation cycles

An invariant coloring gives one freely chosen label to each cycle.
Inserting a point either starts a cycle or splices it into an old one.
The second operation changes the sign and leaves the number of choices alone.
-/
namespace FromAxioms.CycleWeights
open Equiv Equiv.Perm Finset
noncomputable section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (D : Type) [Fintype D] [DecidableEq D]

def weight (σ : Perm X) : ℂ :=
  ∑ c : X → D, ∏ i, if c i = c (σ i) then (1:ℂ) else 0

def sgn (σ : Perm X) : ℂ := ((sign σ : ℤ) : ℂ)

@[simp] theorem sgn_mul (σ τ : Perm X) : sgn (σ * τ) = sgn σ * sgn τ := by
  simp [sgn]

@[simp] theorem sgn_one : sgn (1 : Perm X) = 1 := by simp [sgn]

@[simp] theorem sgn_inv (σ : Perm X) : sgn σ⁻¹ = sgn σ := by simp [sgn]

@[simp] theorem sgn_transpose {x y : X} (h : x ≠ y) : sgn (swap x y) = -1 := by
  simp [sgn, sign_swap h]

theorem relabel (e : X ≃ Y) (σ : Perm X) : weight D (e.permCongr σ) = weight D σ := by
  rw [weight, weight, ← Equiv.sum_comp (e.arrowCongr (Equiv.refl D))]
  refine sum_congr rfl fun c _ => ?_
  rw [← Equiv.prod_comp e]
  simp

theorem conjugate (e σ : Perm X) : weight D (e * σ * e⁻¹) = weight D σ :=
  relabel D e σ

theorem insert_zero {k : ℕ} (σ : Perm (Fin k)) :
    weight D (decomposeFin.symm (0,σ)) = (Fintype.card D : ℂ) * weight D σ := by
  rw [weight, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => D)),Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ, Fin.consEquiv_apply, weight]

theorem insert_succ {k : ℕ} (σ : Perm (Fin k)) (i : Fin k) :
    weight D (decomposeFin.symm (i.succ,σ)) = weight D σ := by
  rw [weight, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => D)),Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, decomposeFin_symm_apply_zero,
    decomposeFin_symm_apply_succ, Fin.cons_zero, Fin.cons_succ, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, one_mul]
  apply prod_congr rfl
  intro j _
  by_cases h : σ j = i
  · simp [h]
  · simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (mt Fin.succ_inj.mp h)]

def factors (d : ℕ) (signed : Bool) (k : ℕ) : ℂ :=
  ∏ i ∈ range k, ((d : ℂ) + (if signed then -1 else 1) * i)

theorem total_fin (k : ℕ) (s : Bool) :
    (∑ σ : Perm (Fin k), (if s then sgn σ else 1) * weight D σ) =
      factors (Fintype.card D) s k := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [show (default : Perm (Fin 0)) = 1 from Subsingleton.elim _ _, weight, factors]
  | succ k ih =>
    rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ,
      show factors (Fintype.card D) s (k+1) =
        factors (Fintype.card D) s k * (Fintype.card D + (if s then -1 else 1) * (k:ℂ)) by unfold factors; rw [prod_range_succ],
      ← ih, sum_mul]
    simp only [insert_zero, insert_succ, sgn, decomposeFin.symm_sign, Fin.succ_ne_zero,
      if_false, if_true, one_mul, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    cases s <;> simp <;> ring

theorem total (s : Bool) :
    (∑ σ : Perm X, (if s then sgn σ else 1) * weight D σ) =
      factors (Fintype.card D) s (Fintype.card X) := by
  rw [← total_fin, ← Equiv.sum_comp (Fintype.equivFin X).permCongr]
  simp [relabel, sgn, sign_permCongr]

def stable (σ : Perm X) (c : X → D) := ∀ i, c i = c (σ i)

instance (σ : Perm X) (c : X → D) : Decidable (stable D σ c) :=
  inferInstanceAs (Decidable (∀ i, c i = c (σ i)))

theorem weight_eq (σ : Perm X) :
    weight D σ = ∑ c : X → D, if stable D σ c then 1 else 0 := by
  simp only [weight, stable, Fintype.prod_boole]
  exact sum_congr rfl fun c _ => by congr 1

theorem pinned (σ : Perm X) (x : X) (d : D) :
    (Fintype.card D : ℂ) * (∑ c : X → D, if stable D σ c ∧ c x = d then (1:ℂ) else 0) =
      weight D σ := by
  have eq (y : D) :
      (∑ c : X → D, if stable D σ c ∧ c x = y then (1:ℂ) else 0) =
      ∑ c : X → D, if stable D σ c ∧ c x = d then (1:ℂ) else 0 := by
    rw [← Equiv.sum_comp ((Equiv.refl X).arrowCongr (swap d y))]
    refine sum_congr rfl fun c _ => ?_
    have e (z : D) : swap d y z = y ↔ z = d := by
      simpa only [swap_apply_left] using (swap d y).injective.eq_iff (a := z) (b := d)
    simp [stable,e]
    congr 1
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  trans ∑ y : D, ∑ c : X → D, if stable D σ c ∧ c x = y then (1:ℂ) else 0
  · exact sum_congr rfl fun i _ => (eq i).symm
  rw [weight_eq]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by by_cases h : stable D σ c <;> simp [h]

theorem split (σ : Perm X) (τ : Perm Y) :
    weight D (σ.sumCongr τ) = weight D σ * weight D τ := by
  rw [weight, ← Equiv.sum_comp (sumArrowEquivProdArrow X Y D).symm, Fintype.sum_prod_type,
    weight,weight, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

omit [Fintype Y] [Fintype D] in
private theorem join_iff (σ : Perm X) (τ : Perm Y) (a : X) (b : Y)
    (c : X → D) (d : Y → D) :
    stable D (swap (Sum.inl a) (Sum.inr b) * σ.sumCongr τ) (Sum.elim c d) ↔
    (stable D σ c ∧ c a = d b) ∧ stable D τ d := by
  let f := Sum.elim c d
  let e : Perm (X ⊕ Y) := swap (.inl a) (.inr b)
  have both : stable D (σ.sumCongr τ) f ↔ stable D σ c ∧ stable D τ d := by
    simp [stable, Sum.forall, f]
  have suff (h : c a = d b) :
      stable D (e * σ.sumCongr τ) f ↔ stable D (σ.sumCongr τ) f := by
    have h' : f (Sum.inl a) = f (Sum.inr b) := h
    simp only [stable,mul_apply,e,apply_swap_eq_self h']
  constructor
  · intro h
    have hsum := Equiv.sum_comp σ (fun i => if f (e (Sum.inl i)) = c a then (1:ℤ) else 0)
    have hleft (i : X) : f (e (Sum.inl (σ i))) = c i := (h (.inl i)).symm
    simp only [hleft] at hsum
    have hrest : ∀ i ∈ univ.erase a, f (e (Sum.inl i)) = c i := by
      intro i hi
      simp [e, f, swap_apply_of_ne_of_ne (show Sum.inl i ≠ (Sum.inl a : X ⊕ Y) by
        simp [(mem_erase.mp hi).1]) (show Sum.inl i ≠ (Sum.inr b : X ⊕ Y) by simp)]
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun i =>
      if f (e (Sum.inl i)) = c a then (1:ℤ) else 0) (mem_univ a)] at hsum
    have hh : c a = d b := by
      have es := sum_congr (s₁ := univ.erase a) rfl (fun i hi =>
        congrArg (fun t => if t = c a then (1:ℤ) else 0) (hrest i hi))
      rw [es] at hsum
      simpa [f,e,eq_comm] using hsum
    exact ⟨⟨(both.mp ((suff hh).mp h)).1,hh⟩,(both.mp ((suff hh).mp h)).2⟩
  · rintro ⟨⟨h,h'⟩,ht⟩
    exact (suff h').mpr (both.mpr ⟨h,ht⟩)

theorem join (σ : Perm X) (τ : Perm Y) (a : X) (b : Y) :
    (Fintype.card D : ℂ) * weight D (swap (Sum.inl a) (Sum.inr b) * σ.sumCongr τ) =
      weight D (σ.sumCongr τ) := by
  rw [weight_eq, ← Equiv.sum_comp (sumArrowEquivProdArrow X Y D).symm, Fintype.sum_prod_type,
    sum_comm, mul_sum, split, weight_eq D τ, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  change _ * (∑ c : X → D, if stable D _ (Sum.elim c d) then (1:ℂ) else 0) = _
  by_cases h : stable D τ d
  · simpa [join_iff, h] using pinned D σ a (d b)
  · simp [join_iff, h]

end
end FromAxioms.CycleWeights
