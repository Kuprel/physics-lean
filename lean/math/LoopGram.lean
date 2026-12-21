import math.LoopPair

/-!
# Reflection positivity for a finite family of open paths

The test uses any one continuous real observable of the endpoint
matrix, evaluated on every path, with arbitrary real coefficients.
Summing over matrix entries gives a positive quadratic form for the
real character.
-/
namespace Theory.LoopPair
noncomputable section
set_option autoImplicit false

open MeasureTheory WilsonTransfer

variable {X G I : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [TopologicalSpace G] [Fintype I] (μ : Measure X) [IsFiniteMeasure μ] (D : C(X,ℝ))
  (u v : I → C(X,G))

def FamilyTest : Prop :=
  ∀ f : G → ℝ, Continuous f → ∀ a : I → ℝ,
    0 ≤ ∫ x, D x * ((∑ i, a i*f (u i x)) * ∑ j, a j*f (v j x)) ∂μ

theorem family_square (p : FamilyTest μ D u v) {K : G → G → ℝ} (k : Squares K)
    (a : I → ℝ) : 0 ≤ ∑ i, ∑ j, a i*a j * read μ D (u i) (v j) K := by
  induction k with
  | basic f h =>
    let t := fun i j x => a i*a j * (D x * (f (u i x) * f (v j x)))
    have it (i j : I) : Integrable (t i j) μ :=
      ((D.continuous.mul ((h.comp (u i).continuous).mul
        (h.comp (v j).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have e (x : X) : D x * ((∑ i, a i*f (u i x)) * ∑ j, a j*f (v j x)) =
        ∑ i, ∑ j, t i j x := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [t]
      ring
    have b := p f h a
    simp_rw [e] at b
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => it i j)] at b
    have y (i : I) : (∫ x, ∑ j, t i j x ∂μ) = ∑ j, ∫ x, t i j x ∂μ :=
      integral_finsetSum _ fun j _ => it i j
    simp only [y,t,integral_const_mul] at b
    exact b
  | add h j ih ij =>
    simp only [add_read _ _ _ _ h j,mul_add,Finset.sum_add_distrib]
    exact add_nonneg ih ij

theorem gram [Group G] {N : Type} [Fintype N] [DecidableEq N] (R : Colour G N)
    (p : FamilyTest μ D u v) (M : I → I → ℝ)
    (e : ∀ i j, (∫ x, D x * R.trace (u i x * (v j x)⁻¹) ∂μ) = M i j) (a : I → ℝ) :
    0 ≤ ∑ i, ∑ j, a i*a j * M i j := by
  have k := family_square μ D u v p (R.squares (continuous_id (X := G))) a
  simpa only [read,id_eq,e] using k

end
end Theory.LoopPair
