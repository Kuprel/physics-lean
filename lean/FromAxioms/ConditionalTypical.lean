import FromAxioms.TypicalSubspace
import FromAxioms.Fano

/-!
# Conditional typical sets

Take the conditional eigenvalue words above a single threshold. They have
a uniform size bound for every input word, and large average mass under
the product distribution. Zero eigenvalues require no logarithm estimates.
-/
namespace FromAxioms.ConditionalTypical
open Finset Real Schumacher Shannon
noncomputable section

variable {X D : Type} [Fintype X] [Fintype D] {p : X → ℝ} {q : X → D → ℝ}
  {n : ℕ} {δ : ℝ}

def joint (p : X → ℝ) (q : X → D → ℝ) (z : X × D) := p z.1 * q z.1 z.2

def cond (q : X → D → ℝ) (x : Word X n) (y : Word D n) := ∏ i, q (x i) (y i)

def mean (p : X → ℝ) (q : X → D → ℝ) := ∑ x, p x * shannon 1 (q x)

def selected (p : X → ℝ) (q : X → D → ℝ) (δ : ℝ) (x : Word X n) :=
  univ.filter fun y => exp (-(n:ℝ)*(mean p q + 2*δ)) ≤ cond q x y

theorem joint_mass (hs : ∑ x, p x = 1) (ht : ∀ x, ∑ y, q x y = 1) :
    ∑ z, joint p q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,← Finset.mul_sum,ht,mul_one,hs]

theorem joint_entropy (p : X → ℝ) (ht : ∀ x, ∑ y, q x y = 1) :
    shannon 1 (joint p q) = shannon 1 p + mean p q := by
  rw [mean,← Fano.chain_rule p ht, EntropySplitting.entropy_sum,Fintype.sum_prod_type,sum_comm]
  simp [joint,EntropySplitting.entropy_sum]

omit [Fintype X] in
theorem cond_mass (ht : ∀ x, ∑ y, q x y = 1) (x : Word X n) : ∑ y, cond q x y = 1 := by
  simpa only [ht,prod_const_one,cond] using (Fintype.prod_sum (fun i y => q (x i) y)).symm

omit [Fintype X] [Fintype D] in
theorem cond_pos (hq : ∀ x y, 0 ≤ q x y) (x : Word X n) (y : Word D n) :
    0 ≤ cond q x y := prod_nonneg fun i _ => hq (x i) (y i)

omit [Fintype X] [Fintype D] in
theorem split (p : X → ℝ) (q : X → D → ℝ) (x : Word X n) (y : Word D n) :
    prob (joint p q) (fun i => (x i,y i)) = prob p x * cond q x y := by
  simp only [prob,joint,cond,prod_mul_distrib]

theorem size (hq : ∀ x y, 0 ≤ q x y) (ht : ∀ x, ∑ y, q x y = 1)
    (p : X → ℝ) (δ : ℝ) (x : Word X n) :
    ((selected p q δ x).card:ℝ) ≤ exp ((n:ℝ)*(mean p q + 2*δ)) := by
  have b : (∑ _y ∈ selected p q δ x, exp (-(n:ℝ)*(mean p q + 2*δ))) ≤ 1 :=
    (sum_le_sum (fun y hy => (mem_filter.mp hy).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        cond_pos hq x i)).trans_eq (cond_mass ht x))
  rw [sum_const,nsmul_eq_mul,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    one_mul] at b
  exact b

theorem good (ht : ∀ x, ∑ y, q x y = 1) (x : Word X n) (y : Word D n)
    (hx : x ∈ typical p δ n) (hy : (fun i => (x i,y i)) ∈ typical (joint p q) δ n) :
    y ∈ selected p q δ x := by
  have a := (spectral_interval hx).2
  have b := (spectral_interval hy).1
  rw [split,joint_entropy p ht] at b
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply le_of_mul_le_mul_left _ (mem_filter.mp hx).2.1
  exact le_trans (mul_le_mul_of_nonneg_right a (exp_pos _).le) (by
    rw [← exp_add,show -(n:ℝ)*(shannon 1 p-δ) + -(n:ℝ)*(mean p q+2*δ) =
      -(n:ℝ)*(shannon 1 p+mean p q+δ) by ring]
    exact b)

variable [DecidableEq X] [DecidableEq D]
def loss {Y : Type} [Fintype Y] [DecidableEq Y] (p : Y → ℝ) (δ : ℝ) (n : ℕ) :=
  ∑ y ∈ (typical p δ n)ᶜ, prob p y

theorem retain (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ x y, 0 ≤ q x y) (ht : ∀ x, ∑ y, q x y = 1) (δ : ℝ) (n : ℕ) :
    1 - (loss p δ n + loss (joint p q) δ n) ≤
      ∑ x : Word X n, prob p x * (∑ y ∈ selected p q δ x, cond q x y) := by
  let pair := fun (x : Word X n) (y : Word D n) i => (x i, y i)
  have e : loss (joint p q) δ n =
      ∑ x : Word X n, ∑ y : Word D n,
        if pair x y ∈ typical (joint p q) δ n then 0 else prob p x * cond q x y := by
    let f := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => D)
    rw [loss,show (typical (joint p q) δ n)ᶜ =
      univ.filter (· ∉ typical (joint p q) δ n) by ext; simp,sum_filter,
      ← Equiv.sum_comp f.symm,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [show f.symm (x,y) = pair x y from rfl,ite_not,pair,split]
  have l : loss p δ n = ∑ x : Word X n, ∑ y : Word D n,
      if x ∈ typical p δ n then 0 else prob p x * cond q x y := by
    rw [loss,show (typical p δ n)ᶜ = univ.filter (· ∉ typical p δ n) by ext; simp,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ typical p δ n <;> simp [hx,← mul_sum,cond_mass ht]
  have t : (1:ℝ) = ∑ x : Word X n, ∑ y : Word D n, prob p x * cond q x y := by
    simp only [← mul_sum,cond_mass ht,mul_one,normalized hs]
  rw [sub_le_iff_le_add,e,l,t]
  simp only [selected,sum_filter,mul_sum,mul_ite,mul_zero,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have z := mul_nonneg (prob_nonneg hp x) (cond_pos hq x y)
  have g : x ∈ typical p δ n → pair x y ∈ typical (joint p q) δ n →
      exp (-(n:ℝ)*(mean p q + 2*δ)) ≤ cond q x y :=
    fun hx hy => (mem_filter.mp (good ht x y hx hy)).2
  split_ifs <;> grind

end
end FromAxioms.ConditionalTypical
