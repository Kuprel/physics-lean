import math.WallDetector
import math.WallCopies

/-!
# A finite sum of ordinary integrals controlling the optimal score

In the monomial of order k, k+2 configurations share the same
wall. Conditional on the common wall the hidden links are integrated
independently with product Haar measure. The two distinguished copies
are both weighted by the observable.
-/
namespace Theory.WallReplicaScore
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonResampling WallMarginal WallReciprocal WallDetector Polynomial

def kernel (b : ℝ) (n : ℕ) : ℝ[X] :=
  2 * approx b n - X * (approx b n * approx b n)

theorem terms (b : ℝ) (n : ℕ) (p : 0 < n) : (kernel b n).natDegree + 1 ≤ 2*n := by
  have h := degree b n
  have a : (2 * approx b n).natDegree ≤ (approx b n).natDegree := by
    rw [two_mul]
    exact (natDegree_add_le _ _).trans (max_le le_rfl le_rfl)
  have c := natDegree_mul_le (p := approx b n) (q := approx b n)
  have d := natDegree_mul_le (p := X) (q := approx b n * approx b n)
  rw [natDegree_X] at d
  have e : (kernel b n).natDegree ≤
      max (2 * approx b n).natDegree (X * (approx b n * approx b n)).natDegree :=
    natDegree_sub_le _ _
  omega

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure (I → G)) [IsProbabilityMeasure μ] (D : C(I → G,ℝ)) (A : Set I)

def finiteScore (b : ℝ) (n : ℕ) (f : C(I → G,ℂ)) :=
  WallCopies.sum μ D A (realPart f) (kernel b n) +
  WallCopies.sum μ D A (imagPart f) (kernel b n)

variable [μ.IsMulLeftInvariant]

theorem cross (f : C(I → G,ℝ)) {a : C(I → G,ℝ)} (j : Uses Aᶜᶜ a) :
    mean μ D (f*a) = ∫ x, (weighted μ D A f * a) x ∂μ := by
  change (∫ x, (D * (f*a)) x ∂μ) / (∫ x, D x ∂μ) = _
  rw [← prior_integral μ Aᶜ,← mul_assoc,prior_product _ _ j,weighted,smul_mul_assoc]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  rw [inv_mul_eq_div]

theorem square (a : C(I → G,ℝ)) (j : Uses Aᶜᶜ a) :
    mean μ D (a*a) = ∫ x, (marginal μ D A * (a*a)) x ∂μ := by
  have u : Uses Aᶜᶜ (a*a) := fun x y h => by simp only [ContinuousMap.mul_apply,j x y h]
  change (∫ x, (D * (a*a)) x ∂μ) / (∫ x, D x ∂μ) = _
  rw [← prior_integral μ Aᶜ,prior_product _ _ u,marginal,smul_mul_assoc]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  rw [inv_mul_eq_div]

variable [μ.IsMulRightInvariant]

theorem component (b : ℝ) (n : ℕ) (f : C(I → G,ℝ)) :
    let a := part μ D A b n f
    WallCopies.sum μ D A f (kernel b n) = 2 * mean μ D (f*a) - mean μ D (a*a) := by
  intro a
  have h := visible μ D A b n f
  rw [WallCopies.compute,cross μ D A f h,square μ D A a h,← integral_const_mul,
    ← integral_sub ((int_cont μ (weighted μ D A f * a)).const_mul 2)
      (int_cont μ (marginal μ D A * (a*a)))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have j (z : ℝ) : (2 : ℝ[X]).eval z = 2 := by simp
  simp only [kernel,eval_sub,eval_mul,eval_X,j,
    ContinuousMap.mul_apply,a,part,ContinuousMap.coe_mk]
  ring

theorem equals (hd : ∀ x, 0 < D x) (b : ℝ) (n : ℕ) (f : C(I → G,ℂ)) :
    finiteScore μ D A b n f = score (tilt μ D) f (detector μ D A b n f) := by
  rw [finiteScore,component,component,score,moment_split μ hd,moment_split μ hd]
  have r : WilsonResampling.realPart (detector μ D A b n f) = part μ D A b n (realPart f) := rfl
  have i : imagPart (detector μ D A b n f) = part μ D A b n (imagPart f) := rfl
  rw [r,i]
  ring

theorem estimate (hd : ∀ x, 0 < D x) {b : ℝ} (p : 0 < b) (r : Ratio D A b)
    (f : C(I → G,ℂ)) :
    let opt := wallVariance μ D hd Aᶜ f + ‖∫ x, f x ∂tilt μ D‖^2
    let q := finiteScore μ D A b ⌈b⌉₊ f
    8 * opt ≤ 9 * q ∧ q ≤ opt := by
  rw [equals μ D A hd]
  exact certified μ hd r p (Nat.le_ceil b) f

end
end Theory.WallReplicaScore
