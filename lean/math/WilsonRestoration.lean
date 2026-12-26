import math.WilsonPropagation

/-!
# Restoring unflagged sites in a signed gas

Restore an excluded unflagged site. Contributions which prevent
restoration consume at least one new flag. Induction first on
remaining flags, then on the exclusion, stops at flags alone.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}

open Real
variable {L : I → ℕ} {k : ℕ} {a w τ : ℝ}

variable {Z : Set X} {root : I → Prop} {B : ℝ}

variable {C : ℕ} {valid : Finset X → ℕ → Prop} {δ : ℝ}


structure Allow (S : I → Finset X) (L : I → ℕ) (valid : Finset X → ℕ → Prop) : Prop where
  shrink : ∀ {T H k}, H ⊆ T → valid T k → valid H k
  grow : ∀ {T k i x}, valid T k → x ∈ T → x ∈ S i → valid (T ∪ S i) (k + L i)

omit [DecidableEq I] in
theorem restore_induction (D : Finset X) (P : Finset X → Prop)
    (base : ∀ T, T ⊆ D → P T)
    (step : ∀ T, ∀ x ∈ T, x ∉ D → P (T.erase x) →
      (∀ H, D \ H ⊂ D \ T → P H) → P T) :
    ∀ T, P T := by
  suffices h : ∀ Y, ∀ T, D \ T = Y → P T by exact fun T => h _ T rfl
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro T
    induction T using Finset.strongInductionOn with
    | _ T inner =>
      intro e
      by_cases h : T ⊆ D
      · exact base T h
      obtain ⟨x,t,z⟩ := not_subset.mp h
      apply step T x t z
      · apply inner _ (erase_ssubset t)
        rw [← e]
        ext y
        by_cases a : y = x
        · simp [a,z]
        simp [a]
      intro H m
      rw [e] at m
      exact ih _ m _ rfl

omit [DecidableEq I] in
theorem new_flag (a : x ∉ D) (p : ∀ i, (A i).Nonempty)
    (z : live S A D (T.erase x) (visit S f x) i ≠ 0) :
    x ∈ S i ∧ D \ (T ∪ S i) ⊂ D \ T := by
  have m : Fits S A D (T.erase x) i := by
    by_contra y
    simp [live,y] at z
  have t := (live_of_live z).1
  obtain ⟨y,h⟩ := p i
  rw [← m.2] at h
  obtain ⟨k,q⟩ := mem_inter.mp h
  refine ⟨t,(ssubset_iff_of_subset (sdiff_subset_sdiff_right _ subset_union_left)).mpr
    ⟨y,mem_sdiff.mpr ⟨q,?_⟩,fun b => (mem_sdiff.mp b).2 (mem_union_right _ k)⟩⟩
  intro v
  apply disjoint_left.mp m.1 k
  exact mem_erase.mpr ⟨fun e => a (e ▸ q),v⟩


omit [DecidableEq X] in
def toll (δ τ : ℝ) (T : Finset X) (k : ℕ) := exp (δ*k + τ*T.card)

omit [DecidableEq I] in
theorem toll_erase (q : x ∈ T) :
    toll δ τ (T.erase x) k = exp (-τ) * toll δ τ T k := by
  have e : ((T.erase x).card:ℝ)+1 = T.card := by exact_mod_cast card_erase_add_one q
  rw [toll,toll,← exp_add]
  congr 1
  linarith only [congrArg (τ * ·) e]

omit [DecidableEq I] in
theorem toll_grow (v : (S i).card ≤ L i * C) (z : 0 ≤ τ) (p : δ+τ*C ≤ a) :
    toll δ τ (T ∪ S i) (k+L i) ≤ exp (a*L i) * toll δ τ T k := by
  rw [toll,toll,← exp_add,exp_le_exp,Nat.cast_add]
  have q : ((T ∪ S i).card : ℝ) ≤ T.card + (L i:ℝ) * C := by
    exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_left v T.card)
  linarith only [mul_le_mul_of_nonneg_left q z,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (L i) : (0:ℝ) ≤ L i)]

omit [DecidableEq I] in
theorem restore_row (l : GasData S A f) (q : Allow S L valid)
    (v : ∀ i, (S i).card ≤ L i * C) (z : 0 ≤ τ) (p : δ+τ*C ≤ a) (b : 0 ≤ B)
    (u : valid T k) (h : x ∈ T) (t : x ∉ D)
    (ih : ∀ H, D \ H ⊂ D \ T → ∀ n, valid H n → ‖sector S A D f H‖ ≤ B * toll δ τ H n)
    (i : I) :
    ‖row S A D (T.erase x) f x i‖ ≤ bill L a (visit S f x) i * (B * toll δ τ T k) := by
  unfold row
  rw [norm_mul]
  by_cases m : live S A D (T.erase x) (visit S f x) i = 0
  · rw [m,norm_zero,zero_mul]
    exact mul_nonneg (bill_pos _) (mul_nonneg b (exp_pos _).le)
  obtain ⟨y,r⟩ := new_flag t l.occupied m
  have e : T.erase x ∪ S i = T ∪ S i := by
    ext a
    by_cases w : a = x
    · simp [w,y]
    simp [w]
  rw [e]
  have w := (ih _ r _ (q.grow u h y)).trans (mul_le_mul_of_nonneg_left (toll_grow (v i) z p) b)
  apply (mul_le_mul (live_bound ..) w (norm_nonneg _) (norm_nonneg _)).trans_eq
  unfold bill
  ring


theorem restore_bound (l : GasData S A f) (q : Allow S L valid)
    (v : ∀ i, (S i).card ≤ L i * C) (z : 0 ≤ τ) (p : δ+τ*C ≤ a) (b : 0 ≤ B)
    (j : exp (-τ)+w ≤ 1) (r : ∀ x, Weighted L a w (visit S f x))
    (base : ∀ T, T ⊆ D → ∀ k, valid T k → ‖sector S A D f T‖ ≤ B * toll δ τ T k) :
    ∀ T k, valid T k → ‖sector S A D f T‖ ≤ B * toll δ τ T k := by
  apply restore_induction D _ base
  intro T x h t first ih k u
  have g := sector_recursion l.inside l.occupied l.paid (l.finite x) D (notMem_erase x T)
  rw [free,ite_eq_right t,one_mul,insert_erase h] at g
  rw [eq_sub_of_add_eq g.symm]
  have m := first k (q.shrink (erase_subset ..) u)
  rw [toll_erase h,mul_left_comm] at m
  have f := (r x).1.mul_right (B * toll δ τ T k)
  have e := restore_row l q v z p b u h t ih
  have a := f.of_nonneg_of_le (fun i => norm_nonneg (row S A D (T.erase x) _ x i)) e
  have y := (norm_tsum_le_tsum_norm a).trans (a.tsum_le_tsum e f)
  rw [tsum_mul_right] at y
  have s : 0 ≤ B * toll δ τ T k := mul_nonneg b (exp_pos _).le
  apply (norm_sub_le _ _).trans
  apply (add_le_add m (y.trans (mul_le_mul_of_nonneg_right (r x).2 s))).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left s j


end
end Theory.WilsonPacking
