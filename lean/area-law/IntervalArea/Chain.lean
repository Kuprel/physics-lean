import IntervalArea.Weights
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import QICLean.ManyBody.Entropy.Filter.BufferDiscount
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Bounds for intervals with different dimensions at different sites

Let n i be the dimension at site i. Only a common upper bound q enters
the estimates. A support lies inside R+1 consecutive sites. Only
supports crossing one of the interval ends contribute to its budget.
We use QICLean's counting lemmas for subsets of a chain and its
conditional entropy estimate for nested regions.
-/
namespace FromAxioms.SpinInterval
open ManyBody Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {L R q : ℕ} {n : Fin L → ℕ} {J : ℝ}

abbrev sites (X : ChainSupport L R) := X.val

def size (q R : ℕ) := (q:ℝ)^(R+1)
def budget (q R : ℕ) := 1 + (chainCrossConst R : ℝ) * Real.log (Real.exp 1 * size q R)^2
def cost (q R : ℕ) (J : ℝ) := (chainCrossConst R : ℝ) * (size q R ^ 2 * J)

theorem support_dim (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (X : ChainSupport L R) :
    (Entropy.supportDim n X.val : ℝ) ≤ size q R := by
  have u : Entropy.supportDim n X.val ≤ q^(R+1) := by
    unfold Entropy.supportDim
    calc
      _ ≤ ∏ _i ∈ X.val, q := Finset.prod_le_prod (fun i _ => h i)
      _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hq X.property.card_le
  unfold size
  exact_mod_cast u

theorem log_budget (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (a b : ℕ) :
    cutLogBudget (sites (L:=L) (R:=R)) n (interval L a b) ≤ budget q R := by
  refine (cutLogBudget_le (d:=size q R) (fun X _ => support_dim hq h X)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_crossingTerms_interval_le a b)) (sq_nonneg _))

theorem energy_budget (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (hJ : 0 ≤ J) (a b : ℕ) :
    (∑ X ∈ crossingTerms (sites (L:=L) (R:=R)) (interval L a b),
      (Entropy.supportDim n X.val : ℝ)^2 * J) ≤ cost q R J := by
  have hle (X : ChainSupport L R) :
      (Entropy.supportDim n X.val : ℝ)^2 * J ≤ size q R ^ 2 * J :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (support_dim hq h X) 2) hJ
  refine (Finset.sum_le_card_nsmul _ _ _ (fun X _ => hle X)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_crossingTerms_interval_le a b))
    (mul_nonneg (sq_nonneg _) hJ)

theorem sites_entropy (hp : ∀ i, 1 ≤ n i) (h : ∀ i, n i ≤ q)
    {ψ : EuclideanSpace ℂ (∀ i, Fin (n i))} (hψ : ‖ψ‖ = 1) (B : Finset (Fin L)) :
    regionEntropy ψ B ≤ B.card * Real.log q := by
  let : ∀ i, NeZero (n i) := fun i => ⟨Nat.ne_of_gt (hp i)⟩
  refine (regionEntropy_le_log_card (fun i => Fin (n i)) hψ B).trans ?_
  have dim : Fintype.card (RegionConfig (fun i => Fin (n i)) B) ≤ q^B.card := by
    simp only [RegionConfig,Fintype.card_pi,Fintype.card_fin]
    refine (Finset.prod_le_prod (g:=fun _ => q)
      (fun i _ => h i.val)).trans ?_
    simp
  have hpos : 0 < (Fintype.card (RegionConfig (fun i => Fin (n i)) B) : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  rw [← Real.log_pow]
  exact Real.log_le_log hpos (by exact_mod_cast dim)

/-- The jth outer interval has a margin of jR sites at either end.
Truncation at the ends of the finite chain is implicit in interval. -/
def margin (L R a b j : ℕ) := interval L (a-j*R) (b+j*R) \ interval L a b

theorem nested (L R a b : ℕ) : Monotone (margin L R a b) := by
  intro j k hj
  have h := Nat.mul_le_mul_right R hj
  exact Finset.sdiff_subset_sdiff (interval_mono (by omega) (by omega)) le_rfl

theorem outer (L R a b j : ℕ) :
    interval L a b ∪ margin L R a b j = interval L (a-j*R) (b+j*R) :=
  Finset.union_sdiff_of_subset (interval_mono (by omega) (by omega))

theorem unique_shell (a b : ℕ) (X : ChainSupport L R) {j k : ℕ}
    (hj : (∃ v ∈ X.val, v ∈ interval L a b ∪ margin L R a b (j+1)) ∧
      ∃ v ∈ X.val, v ∉ interval L a b ∪ margin L R a b (j+1))
    (hk : (∃ v ∈ X.val, v ∈ interval L a b ∪ margin L R a b (k+1)) ∧
      ∃ v ∈ X.val, v ∉ interval L a b ∪ margin L R a b (k+1)) : j = k := by
  rw [outer] at hj hk
  exact le_antisymm (le_of_not_gt fun h => not_splits_two_shells X.property h hk hj)
    (le_of_not_gt fun h => not_splits_two_shells X.property h hj hk)
end
end FromAxioms.SpinInterval
