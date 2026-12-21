import math.MomentApproximation
import math.SymmetricMomentsAdjacent

/-!
# Moment approximation of a finite prefix and the universal relative ratio bound
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open SymmetricMoments
variable {M : ℕ → ℝ} {m i j k : ℕ}

theorem below_tangent {u : ℕ → ℝ} (h : Monotone (fun i => u (i+1)-u i)) (i j : ℕ) :
    u j + ((i:ℝ)-j)*(u (j+1)-u j) ≤ u i := by
  rcases le_total j i with t|t
  · induction i, t using Nat.le_induction with
    | base => simp
    | succ i t ih =>
      push_cast
      linarith only [ih,h t]
  induction t using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    push_cast at ih
    linarith only [ih,h hi.le]

theorem nat_slopes (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    OrderedSlopes (fun j : Fin (m+1) => (j.val:ℝ)) (fun j => log (M j)) := by
  intro i j k u v
  dsimp only
  have a := increments p q
  apply le_trans (b:=log (M (j.val+1))-log (M j))
  · rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show i.val < j.val from u)))]
    linarith only [below_tangent (u:=fun i => log (M i)) a i j]
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show j.val < k.val from v)))]
  linarith only [below_tangent (u:=fun i => log (M i)) a k j]

theorem finite_prefix (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    ∃ a x : Fin (m+1) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j ≤ m, M j < ∑ i, a i * (x i)^j ∧ ∑ i, a i * (x i)^j < 2*M j := by
  obtain ⟨a,x,u,v,h⟩ := two (show StrictMono (fun j : Fin (m+1) => (j.val:ℝ)) from
    fun _ _ e => Nat.cast_lt.mpr (Fin.lt_def.mp e))
    (fun i : Fin (m+1) => p i) (nat_slopes p q m)
  refine ⟨a,x,u,v,fun j k => ?_⟩
  simpa only [Real.rpow_natCast] using h ⟨j,Nat.lt_succ_of_le k⟩

theorem three_fifths {A B C D g : ℝ} (p : 0 < A) (q : 0 < B) (r : 0 < g)
    (a : A < C) (b : C < 2*A) (c : B < D) (d : D < 2*B) :
    (1-3/5)*(g*(A/B)) < (4/5*g)*(C/D) ∧
      (4/5*g)*(C/D) < (1+3/5)*(g*(A/B)) := by
  have t := q.trans c
  constructor
  · field_simp
    linarith only [mul_lt_mul_of_pos_right a q,mul_lt_mul_of_pos_left d p]
  field_simp
  linarith only [mul_lt_mul_of_pos_right b q,mul_lt_mul_of_pos_left c p]

end
end Theory.MomentApproximation
