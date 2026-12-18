import math.MaxwellOpticalMetric

/-!
# Symmetry and the metric cone of the six-component principal symbol
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff

open Sum

def unit (k : Index) : Space := Pi.single k 1
def block (Z : Mat) (k i j : Index) := Z i ⬝ᵥ unit k ⨯₃ Z j

def principal (Z : Mat) (k : Index) : Six → Six → ℝ
  | inl _, inl _ => 0
  | inr _, inr _ => 0
  | inl i, inr j => block Z k i j
  | inr i, inl j => -block Z k i j

theorem cross_at (x y : Space) (i : Index) :
    (x ⨯₃ y) i = x (i+1)*y (i+2) - x (i+2)*y (i+1) := by
  fin_cases i <;> rfl

theorem skew (Z : Mat) (k i j) : block Z k i j = -block Z k j i := by
  rw [block,block,triple_product_permutation,triple_product_permutation (Z j),
    ← dotProduct_neg,cross_anticomm]

theorem symmetric (Z : Mat) (k) (i j : Six) : principal Z k i j = principal Z k j i := by
  cases i <;> cases j
  · rfl
  · exact skew _ _ _ _
  · exact (skew _ _ _ _).symm
  · rfl

theorem block_form (Z : Mat) (k) (x y : Space) :
    (∑ i, ∑ j, block Z k i j * x i * y j) =
      (x ᵥ* Z) ⬝ᵥ unit k ⨯₃ (y ᵥ* Z) := by
  simp only [block,vecMul_eq_sum,map_sum,map_smul,sum_dotProduct,dotProduct_sum,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem principal_form (Z : Mat) (k) (v : Six → ℝ) :
    (∑ i, ∑ j, principal Z k i j * v i * v j) =
      2 * (((v ∘ inl) ᵥ* Z) ⬝ᵥ unit k ⨯₃ ((v ∘ inr) ᵥ* Z)) := by
  rw [← block_form,two_mul]
  simp only [Fintype.sum_sum_type,principal,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,Function.comp_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [skew Z k j i]; ring

theorem assemble_symbol (Z : Mat) (v : Six → ℝ) (ξ : Space) :
    (∑ k, ξ k * ∑ i, ∑ j, principal Z k i j * v i * v j) =
      2 * (((v ∘ inl) ᵥ* Z) ⬝ᵥ ξ ⨯₃ ((v ∘ inr) ᵥ* Z)) := by
  simp_rw [principal_form,triple_product_permutation ((v ∘ inl) ᵥ* Z)]
  simp only [unit,single_dotProduct,one_mul]
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem principal_bound {Z W : Mat} (h : Z * W = 1) (v : Six → ℝ) (ξ : Space) :
    |∑ k, ξ k * ∑ i, ∑ j, principal Z k i j * v i * v j| ≤
      speed Z W ξ * ∑ i, (v i)^2 := by
  rw [assemble_symbol,Fintype.sum_sum_type]
  simpa only [dotProduct,sq,Function.comp_apply] using symbol_bound h (v ∘ inl) (v ∘ inr) ξ

end
end Theory.CurvedMaxwell
