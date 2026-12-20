import math.FermionGround

/-!
# Every alternating polynomial is a filled sea times a symmetric polynomial

Identify two coordinates. The polynomial vanishes, so their difference
divides it. Dividing out one pair leaves vanishing for all remaining
pairs because the polynomial ring is a domain.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Equiv

variable {n : ℕ}

def Alternating (p : Poly (Fin n)) : Prop :=
  ∀ σ : Perm (Fin n), rename σ p = Perm.sign σ * p

theorem sea_alternating (n : ℕ) : Alternating (sea n) := alternating

private def merge (i j x : Fin n) := if x = j then i else x

private theorem difference_dvd (i j : Fin n) (p : Poly (Fin n)) :
    X j - X i ∣ p - rename (merge i j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p a h =>
    have d : (X j - X i : Poly (Fin n)) ∣ X a - X (merge i j a) := by
      by_cases ha : a = j <;> simp [merge, ha]
    rw [map_mul, rename_X]
    convert dvd_add (dvd_mul_of_dvd_left h (X a))
      (dvd_mul_of_dvd_right d (rename (merge i j) p)) using 1
    ring

private theorem merge_zero {p : Poly (Fin n)} (h : Alternating p)
    (i j : Fin n) (d : i ≠ j) : rename (merge i j) p = 0 := by
  have eq : merge i j ∘ ⇑(swap i j) = merge i j := by
    funext a
    by_cases hi : a = i
    · simp [hi, merge, d]
    by_cases hj : a = j
    · simp [hj, merge, d]
    rw [Function.comp_apply, swap_apply_of_ne_of_ne hi hj]
  have e := congrArg (rename (merge i j)) (h (swap i j))
  rw [rename_rename, eq, Perm.sign_swap d] at e
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, map_neg] at e
  exact neg_eq_self.mp e.symm

private theorem divide_factors (s : Finset (Entry n)) (h : ∀ a ∈ s, a.1 < a.2)
    (p : Poly (Fin n)) (z : ∀ a ∈ s, rename (merge a.1 a.2) p = 0) :
    ∏ a ∈ s, (X a.2 - X a.1) ∣ p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have d := difference_dvd a.1 a.2 p
    rw [z a (mem_insert_self _ _), sub_zero] at d
    obtain ⟨q,rfl⟩ := d
    rw [prod_insert ha]
    refine mul_dvd_mul_left _ (ih (fun b hb => h b (mem_insert_of_mem hb)) q ?_)
    intro b hb
    have ne : merge b.1 b.2 a.2 ≠ merge b.1 b.2 a.1 := by
      have da := h a (mem_insert_self _ _)
      have db := h b (mem_insert_of_mem hb)
      have diff : a ≠ b := ne_of_mem_of_not_mem hb ha |>.symm
      unfold merge
      grind
    have e := z b (mem_insert_of_mem hb)
    rw [map_mul, map_sub, rename_X, rename_X] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (X_injective.ne ne))

theorem sea_dvd {p : Poly (Fin n)} (h : Alternating p) : sea n ∣ p := by
  have e : sea n = ∏ a : Entry n with a.1 < a.2, (X a.2 - X a.1) := by
    rw [sea_prod, prod_filter, Fintype.prod_prod_type]
    apply prod_congr rfl
    intro i _
    rw [show Ioi i = univ.filter (fun j => i < j) by ext; simp, prod_filter]
  rw [e]
  exact divide_factors _ (fun _ ha => (mem_filter.mp ha).2) p
    (fun a ha => merge_zero h a.1 a.2 (mem_filter.mp ha).2.ne)

theorem factor_iff {p : Poly (Fin n)} :
    Alternating p ↔ ∃ q : Poly (Fin n), q.IsSymmetric ∧ p = q * sea n := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := sea_dvd h
    rw [mul_comm] at e
    refine ⟨q, fun σ => ?_, e⟩
    apply mul_right_cancel₀ (show rename σ (sea n) ≠ 0 from fun z =>
      sea_ne n ((rename_injective _ σ.injective) (z.trans (map_zero _).symm)))
    rw [← map_mul, ← e, h, alternating, e]
    ring
  · rintro ⟨q,h,rfl⟩ σ
    rw [map_mul, h, alternating]
    ring

end
end Theory.MatrixOscillator
