import math.SymmetricMomentsEnvelope

/-!
# Equality at the inner spacing

When the inner normalized geometric mean equals one, the weighted
variable is constant almost everywhere on the positive part of the
weight. Every further finite centered reading is then one.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

def allowed (a b A B : ℝ) := (A = 1 ∧ B = 1) ∨ (1 < A ∧ boundary a b A ≤ B)

theorem collapse (j : Sample μ w X a L R)
    (p : 0 < a) (l : 0 < L) (r : 0 < R)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (e : (∫ x, w x ∂μ) = √(L*R)) :
    ∃ z, ∀ᵐ x ∂μ, w x = 0 ∨ X x = z := by
  obtain ⟨z,d⟩ := j.attain p l r
  have g : 0 ≤ᵐ[μ] fun x => centered w X a z x - w x := by
    filter_upwards [h] with x u
    exact sub_nonneg.mpr (le_mul_of_one_le_right u (one_le_cosh _))
  have y : (fun x => centered w X a z x - w x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae g ((j.finite z).sub i)).mp
    rw [integral_sub (j.finite z) i,d,e,sub_self]
  refine ⟨z,?_⟩
  filter_upwards [y] with x f
  change w x * cosh (a*(X x-z)) - w x = 0 at f
  rw [← mul_sub_one] at f
  rcases mul_eq_zero.mp f with v|v
  · exact Or.inl v
  right
  by_contra n
  exact (one_lt_cosh.mpr (mul_ne_zero p.ne' (sub_ne_zero.mpr n))).ne' (sub_eq_zero.mp v)

theorem forced (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (l : 0 < L) (r : 0 < R) (u : 0 < U) (v : 0 < V)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (m : 0 < M) (e : (∫ x, w x ∂μ) = M) :
    allowed a b (√(L*R)/M) (√(U*V)/M) := by
  have y := j.minimum_one p l r i h
  rw [e] at y
  rcases y.eq_or_lt with f|f
  · obtain ⟨z,d⟩ := collapse j p l r i h (e.trans f)
    have eq : (∫ x, centered w X b z x ∂μ) = ∫ x, w x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [d] with x g
      rcases g with g|g <;> simp [centered,g]
    have a₁ := k.lower u v z
    rw [eq] at a₁
    have a₂ := le_antisymm a₁ (k.minimum_one (p.trans q) u v i h)
    exact Or.inl ⟨(div_eq_one_iff_eq m.ne').mpr f.symm,(div_eq_one_iff_eq m.ne').mpr (a₂.trans e)⟩
  exact Or.inr ⟨(one_lt_div m).mpr f,envelope j k p q l r u v i h m e⟩

end
end Theory.SymmetricMoments
