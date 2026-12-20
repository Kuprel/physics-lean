import math.FilteredSlice

/-!
# A weighted lowering rule on Slater determinants

An occupied level supplies its own radial average. When all
permitted moves start at one level the average factors out.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock QuantumField Finset
open scoped InnerProductSpace ComplexConjugate

variable {n l r : ℕ} {y : ℝ}

theorem form_sum {ι : Type} (s : Finset ι) (p : ι → Fock (Fin n)) (q : Fock (Fin n))
    {f : ℂ → ℂ} (hf : Test f) :
    form f (∑ i ∈ s, p i) q = ∑ i ∈ s, form f (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form,symbol,FockSlice.atPoint]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,form_add hf,ih]

theorem filtered_det (h : l ≤ r) (hy : 0 < y) (s : Levels n) (q : Fock (Fin n)) :
    form (filterMode l r y) (det s) q =
      ∑ j, (average (s j) r y:ℂ) *
        ⟪embed (((s j).descFactorial l:ℂ) • det (Slater.lower s j l)),embed q⟫_ℂ := by
  have sign (σ : Equiv.Perm (Fin n)) (p : Fock (Fin n)) :
      σ.sign • p = ((σ.sign:ℤ):ℂ) • p := by rw [Int.cast_smul_eq_zsmul]; rfl
  simp only [expansion,form_sum _ _ _ (filter_test h hy),sign,form_scalar,
    filtered_product h hy,Finset.mul_sum,Finset.smul_sum,map_sum,sum_inner]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  simp only [map_smul,inner_smul_left]
  ring

theorem filter_single (h : l ≤ r) (hy : 0 < y) (s : Levels n) (q : Fock (Fin n)) (m : ℕ)
    (one : ∀ j, s j ≠ m → ((s j).descFactorial l:ℂ) • det (Slater.lower s j l) = 0) :
    form (filterMode l r y) (det s) q =
      average m r y * ⟪embed (down n l (det s)),embed q⟫_ℂ := by
  rw [filtered_det h hy,down_det,map_sum,sum_inner,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : s j = m
  · rw [e]
  rw [one j e,map_zero,inner_zero_left,mul_zero,mul_zero]

end
end Theory.Husimi
