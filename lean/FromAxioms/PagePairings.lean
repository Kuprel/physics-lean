import FromAxioms.HaarWick
import FromAxioms.PageMoments

/-!
# Reducing integer power traces to a finite permutation count

In a cyclic trace the row labels advance by one, while the column labels
of each amplitude and its conjugate agree. A pairing σ therefore permits
precisely the column colorings fixed by σ and the row colorings fixed by
the product of the cyclic shift with σ.
-/
namespace FromAxioms.PagePairings
open Finset Matrix HaarEntropy HaarWick PageMoments MeasureTheory
noncomputable section
variable {M I : Type} [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem paths (A : Matrix M M ℂ) (k : ℕ) (a b : M) :
    (A^(k+1)) a b = ∑ p : Fin k → M, ∏ j : Fin (k+1),
      A (Fin.cons (α := fun _ => M) a p j) (Fin.snoc (α := fun _ => M) p b j) := by
  induction k generalizing a with
  | zero => simp [Fin.snoc]
  | succ k ih =>
    rw [pow_succ' A (k+1),mul_apply,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => M)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    change _ = A (Fin.cons (α := fun _ => M) a (Fin.cons c p) 0)
      (Fin.snoc (α := fun _ => M) (Fin.cons c p) b 0) * _
    simp only [show (Fin.consEquiv (fun _ : Fin (k+1) => M)) (c,p) =
      Fin.cons (α := fun _ => M) c p from rfl,← Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero,Fin.cons_succ]

omit [Fintype I] [DecidableEq I] in
theorem cyclic (A : Matrix M M ℂ) (k : ℕ) :
    (A^(k+1)).trace = ∑ p : Fin (k+1) → M, ∏ j, A (p j) (p (finRotate _ j)) := by
  rw [trace,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => M)),Fintype.sum_prod_type]
  simp only [diag_apply,paths,Fin.snoc_eq_cons_rotate,Fin.consEquiv_apply]

def word {k : ℕ} (a : Fin k → M) (b : Fin k → I) (z : Space M I) :=
  ∏ j, z (b j) (a j) * star (z (b j) (a (finRotate k j)))

omit [DecidableEq I] in
theorem expansion (z : Space M I) (k : ℕ) :
    (state z ^ (k+1)).trace = ∑ a : Fin (k+1) → M, ∑ b : Fin (k+1) → I, word a b z := by
  rw [cyclic]
  refine sum_congr rfl fun a _ => ?_
  simp only [state,ReducedColumn.gram,Matrix.sum_apply,Universal.ketbra_apply]
  exact Fintype.prod_sum (fun j i => z i (a j) * star (z i (a (finRotate _ j))))

def fixed (D : Type) [Fintype D] [DecidableEq D] {k : ℕ} (σ : Equiv.Perm (Fin k)) :=
  ∑ c : Fin k → D, ∏ i, if c i = c (σ i) then (1:ℂ) else 0

def count (M I : Type) [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I] (k : ℕ) :=
  ∑ σ : Equiv.Perm (Fin k), fixed M (finRotate k * σ) * fixed I σ

variable [Nonempty M] [Nonempty I]

theorem average_word {k : ℕ} (a : Fin k → M) (b : Fin k → I) :
    normalizer (Fintype.card M * Fintype.card I) k *
      (∫ z, word a b z ∂haar M I) =
        ∑ σ : Equiv.Perm (Fin k),
          (∏ i, if a i = a ((finRotate k * σ) i) then (1 : ℂ) else 0) *
          (∏ i, if b i = b (σ i) then (1 : ℂ) else 0) := by
  refine (HaarWick.array_moments (fun i => (a i,b i))
    (fun i => (a (finRotate _ i),b i))).trans ?_
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Prod.mk.injEq,Equiv.Perm.mul_apply]
  split_ifs <;> simp_all

theorem integral (k : ℕ) :
    normalizer (Fintype.card M * Fintype.card I) (k+1) *
      (∫ z, (state z ^ (k+1)).trace ∂haar M I) = count M I (k+1) := by
  have int (a : Fin (k+1) → M) (b : Fin (k+1) → I) :
      Integrable (word a b) (haar M I) :=
    HaarRotation.integrable uniform (by unfold word; fun_prop)
  have rows (a : Fin (k+1) → M) :
      Integrable (fun z => ∑ b : Fin (k+1) → I, word a b z) (haar M I) :=
    integrable_finsetSum _ (fun b _ => int a b)
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun a _ => rows a),Finset.mul_sum]
  simp_rw [integral_finsetSum _ (fun b _ => int _ b),Finset.mul_sum,average_word]
  unfold count fixed
  simp only [sum_mul]
  simp only [mul_sum]
  simp_rw [sum_comm (γ := Fin (k+1) → I) (α := Equiv.Perm (Fin (k+1)))]
  rw [sum_comm]

theorem real_power {k : ℕ} {r : ℝ}
    (h : count M I (k+1) = normalizer (Fintype.card M * Fintype.card I) (k+1) * (r : ℂ)) :
    (∫ z, ((state z ^ (k+1)).trace).re ∂haar M I) = r := by
  have nz : normalizer (Fintype.card M * Fintype.card I) (k+1) ≠ 0 := by
    rw [normalizer,prod_ne_zero_iff]
    intro j _
    exact_mod_cast (Nat.add_pos_left (Nat.mul_pos (Fintype.card_pos (α := M))
      (Fintype.card_pos (α := I))) j).ne'
  have e := mul_left_cancel₀ nz ((integral k).trans h)
  have c : Continuous (fun z : Space M I => state z) := by
    apply continuous_matrix
    intro a b
    simp only [state,ReducedColumn.gram,Matrix.sum_apply,Universal.ketbra_apply]
    fun_prop
  have int : Integrable (fun z => (state z ^ (k+1)).trace) (haar M I) :=
    HaarRotation.integrable uniform (by simp only [trace,diag_apply]; fun_prop)
  exact (integral_re int).trans (congrArg Complex.re e)

/-- A sufficient finite combinatorial identity. No integrals or random
variables remain in the premise. -/
theorem of_count (h : Fintype.card M ≤ Fintype.card I)
    (enum : ∀ k, count M I (k+1) = normalizer (Fintype.card M * Fintype.card I) (k+1) *
      (moment (Fintype.card M) (Fintype.card I) k : ℂ)) :
    (∫ z, subsystem M I z ∂haar M I) = page (Fintype.card M) (Fintype.card I) :=
  of_power_traces h fun _ => real_power (enum _)

omit [Nonempty M] [Nonempty I] in
theorem fixed_one (k : ℕ) (D : Type) [Fintype D] [DecidableEq D] :
    fixed D (1 : Equiv.Perm (Fin k)) = (Fintype.card D : ℂ)^k := by
  simp [fixed]

private theorem fixed_swap (D : Type) [Fintype D] [DecidableEq D] :
    fixed D (finRotate 2) = Fintype.card D := by
  rw [fixed,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => D)),Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => D)),Fintype.sum_prod_type]
  simp [Fin.prod_univ_two,finRotate_apply,Fin.consEquiv_apply,show (1:Fin 2)+1=0 by decide,
    show ∀ x y : D, (if x = y then (1 : ℂ) else 0) *
      (if y = x then 1 else 0) = (if x = y then 1 else 0) by intros; split_ifs <;> grind]

/-- The first nonconstant trace moment, mean purity, in all dimensions. -/
theorem purity :
    (∫ z, ((state z ^ 2).trace).re ∂haar M I) =
      ((Fintype.card M : ℝ) + Fintype.card I) / (Fintype.card M * (Fintype.card I : ℝ) + 1) := by
  apply real_power (k := 1)
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,finRotate 2} := by decide
  have s : finRotate 2 * finRotate 2 = 1 := by decide
  rw [count,h,sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ finRotate 2 by decide),
    mul_one,s,fixed_swap,fixed_swap,fixed_one,fixed_one]
  have nz : ((Fintype.card M : ℂ)*Fintype.card I + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card M*Fintype.card I))
  simp only [normalizer,Finset.prod_range_succ,Finset.prod_range_zero,Nat.cast_zero,Nat.cast_one,
    Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp
  ring

end
end FromAxioms.PagePairings
