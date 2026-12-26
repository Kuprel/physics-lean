import Mathlib
import math.Irreducible

/-!
# Diameter of a connected union of balls in a discrete metric

Each step of a path changes its distance from the origin by at
most one. Thus every intermediate radius occurs, and each ball
accounts for at most 2M+1 different radii.
-/

set_option autoImplicit false

namespace Theory.WilsonCovers
noncomputable section
open Finset Real
open scoped Classical
variable {X : Type*} {M : ℕ} {B D : Finset X} {x y : X}
  {dist : X → X → ℕ}

theorem all_radii (z : dist x x = 0) (t : ∀ i j, dist x j ≤ dist x i + dist i j)
    (a : x ∈ B)
    (h : Relation.ReflTransGen (fun i j => i ∈ B ∧ j ∈ B ∧ dist i j ≤ 1) x y) :
    Iic (dist x y) ⊆ B.image (dist x) := by
  induction h with
  | refl =>
    intro v b
    rw [mem_Iic,z] at b
    exact mem_image.mpr ⟨x,a,by omega⟩
  | @tail i j _ e ih =>
    intro v b
    have c := mem_Iic.mp b
    by_cases q : v ≤ dist x i
    · exact ih (mem_Iic.mpr q)
    obtain ⟨_,o,u⟩ := e
    exact mem_image.mpr ⟨j,o,by have := t i j; omega⟩

theorem span (z : dist x x = 0) (s : ∀ i j, dist i j = dist j i)
    (t : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (a : x ∈ B) (u : ∀ i ∈ B, ∃ c ∈ D, dist c i ≤ M)
    (h : Relation.ReflTransGen (fun i j => i ∈ B ∧ j ∈ B ∧ dist i j ≤ 1) x y) :
    dist x y + 1 ≤ D.card * (2*M+1) := by
  let L (c : X) := Icc (dist x c - M) (dist x c + M)
  have b : B.image (dist x) ⊆ D.biUnion L := by
    intro r hr
    obtain ⟨i,e,rfl⟩ := mem_image.mp hr
    obtain ⟨c,l,v⟩ := u i e
    have f := t x i c
    rw [s i c] at f
    exact mem_biUnion.mpr ⟨c,l,mem_Icc.mpr (by have := t x c i; omega)⟩
  have d (c : X) : (L c).card ≤ 2*M+1 := by
    unfold L
    rw [Nat.card_Icc]
    omega
  have y := card_le_card ((all_radii z (t x) a h).trans b)
  rw [Nat.card_Iic] at y
  exact (y.trans card_biUnion_le).trans
    ((sum_le_sum (fun c _ => d c)).trans_eq (by rw [sum_const,smul_eq_mul]))


section
variable {I V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
  {w : I → ℝ} {L : I → ℕ} {a b : ℝ} {f g : I → V}

theorem covered_summable (p : 0 ≤ a)
    (r : Summable (fun i => exp (a*L i) * w i)) (e : ∀ i, ‖f i‖ ≤ w i) :
    Summable f :=
  r.of_norm_bounded fun i => (e i).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans (e i)) (one_le_exp (by positivity)))

omit [CompleteSpace V] in
theorem covered_absolute (p : 0 ≤ a)
    (r : Summable (fun i => exp (a*L i) * w i)) (e : ∀ i, ‖f i‖ ≤ w i) :
    Summable (fun i => ‖f i‖) :=
  r.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => (e i).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans (e i)) (one_le_exp (by positivity)))


omit [CompleteSpace V] in
theorem covered_norm (p : 0 ≤ a)
    (r : Summable (fun i => exp (a*L i) * w i)) (y : (∑' i, exp (a*L i)*w i) ≤ b)
    (e : ∀ i, ‖f i‖ ≤ w i) : ‖∑' i, f i‖ ≤ b := by
  apply (norm_tsum_le_tsum_norm (f:=f) (covered_absolute (f:=f) p r e)).trans
  exact ((covered_absolute (f:=f) p r e).tsum_le_tsum (fun i => (e i).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans (e i)) (one_le_exp (by positivity)))) r).trans y

omit [CompleteSpace V] in
theorem tail_variation (p : 0 ≤ a)
    (r : Summable (fun i => exp (a*L i) * w i)) (y : (∑' i, exp (a*L i)*w i) ≤ b)
    (h : ∀ i, ‖f i‖ ≤ w i) (l : ∀ i, ‖g i‖ ≤ w i)
    {n : ℕ} (e : ∀ i, L i < n → f i = g i) :
    (∑' i, ‖f i - g i‖) ≤ 2*exp (-a*n)*b := by
  have s : Summable (fun i => ‖f i - g i‖) :=
    ((covered_absolute p r h).add (covered_absolute p r l)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => norm_sub_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left y (by positivity))
  rw [← tsum_mul_left]
  apply s.tsum_le_tsum _ (r.mul_left _)
  intro i
  have z := (norm_nonneg _).trans (h i)
  by_cases q : L i < n
  · rw [e i q,sub_self,norm_zero]
    positivity
  apply (norm_sub_le _ _).trans ((add_le_add (h i) (l i)).trans ?_)
  rw [← two_mul,← mul_assoc,mul_assoc 2,← exp_add, mul_assoc 2]
  have j : (n:ℝ) ≤ L i := by exact_mod_cast le_of_not_gt q
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left z (one_le_exp (by nlinarith))) (by norm_num)

theorem tail_bound (p : 0 ≤ a)
    (r : Summable (fun i => exp (a*L i) * w i)) (y : (∑' i, exp (a*L i)*w i) ≤ b)
    (h : ∀ i, ‖f i‖ ≤ w i) (l : ∀ i, ‖g i‖ ≤ w i)
    {n : ℕ} (e : ∀ i, L i < n → f i = g i) :
    ‖(∑' i, f i) - (∑' i, g i)‖ ≤ 2*exp (-a*n)*b := by
  have s : Summable (fun i => ‖f i - g i‖) :=
    ((covered_absolute p r h).add (covered_absolute p r l)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => norm_sub_le _ _)
  rw [← (covered_summable p r h).tsum_sub (covered_summable p r l)]
  apply (norm_tsum_le_tsum_norm s).trans
  exact tail_variation p r y h l e

end

end
end Theory.WilsonCovers
