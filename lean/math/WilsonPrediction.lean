import math.WilsonWalls

/-!
# Least squares on nested exteriors

A prediction on the smaller exterior need not be optimal. Compare
its score with that of a fitted prediction on the larger exterior.
The price for the fit is its mean square distance from the exact
conditional mean, even for complex observables.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def moment (ν : Measure X) (f a : C(X,ℂ)) : ℝ := (∫ x, f x * star (a x) ∂ν).re

def score (ν : Measure X) (f a : C(X,ℂ)) := 2 * moment ν f a - moment ν a a

variable {ι : Type} [Fintype ι]

def predict (T : C(X,X)) (a b : ι → C(X,ℂ)) := ∑ i, star (a i) * (b i).comp T

def outer (a : ι → C(X,ℂ)) (ij : ι × ι) := a ij.1 * star (a ij.2)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem outer_budget {a : ι → C(X,ℂ)} {A : ℝ} (h : ∀ x, ∑ i, ‖a i x‖^2 ≤ A)
    (x : X) : ∑ ij, ‖outer a ij x‖^2 ≤ A^2 := by
  rw [Fintype.sum_prod_type]
  simp only [outer,ContinuousMap.mul_apply,ContinuousMap.star_apply,norm_mul,norm_star,
    mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [← sq]
  exact pow_le_pow_left₀ (by positivity) (h x) _

theorem predict_moment (ν : Measure X) [IsFiniteMeasure ν] (T : C(X,X))
    (a b : ι → C(X,ℂ)) (f : C(X,ℂ)) :
    moment ν f (predict T a b) =
      ∑ i, (∫ x, f x * a i x * star (b i (T x)) ∂ν).re := by
  have u (i) : Integrable (fun x => f x * a i x * star (b i (T x))) ν :=
    ((f.continuous.mul (a i).continuous).mul ((b i).continuous.comp T.continuous).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [moment,← Complex.re_sum,← integral_finsetSum _ (fun i _ => u i)]
  simp only [predict,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    ContinuousMap.comp_apply,star_sum,star_mul',star_star,Finset.mul_sum,mul_assoc]

theorem predict_square (ν : Measure X) [IsFiniteMeasure ν] (T : C(X,X))
    (a b : ι → C(X,ℂ)) :
    moment ν (predict T a b) (predict T a b) =
      ∑ ij, (∫ x, star (outer a ij x) * outer b ij (T x) ∂ν).re := by
  have u (ij) : Integrable (fun x => star (outer a ij x) * outer b ij (T x)) ν :=
    ((outer a ij).continuous.star.mul ((outer b ij).continuous.comp T.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [moment,← Complex.re_sum,← integral_finsetSum _ (fun i _ => u i)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [predict,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    ContinuousMap.comp_apply,star_sum,star_mul',star_star,Fintype.sum_prod_type,Finset.sum_mul,
    Finset.mul_sum,outer]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
include p in
theorem moment_split (f a : C(I → G,ℂ)) :
    moment (tilt μ D) f a =
      mean μ D (realPart f * realPart a) + mean μ D (imagPart f * imagPart a) := by
  have := tilt_prob μ D p
  have i : Integrable (fun x => f x * star (a x)) (tilt μ D) :=
    (f.continuous.mul a.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [moment,← RCLike.re_eq_complex_re,← integral_re i,← map_add,← integral_tilt μ D p]
  simp only [RCLike.re_eq_complex_re,ContinuousMap.add_apply,ContinuousMap.mul_apply,realPart,imagPart,
    ContinuousMap.coe_mk,Complex.star_def,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    mul_neg,sub_neg_eq_add]

def partError (S : Set I) (f a : C(I → G,ℝ)) :=
  let d := resample μ D p S f - a
  mean μ D (d*d)

def fitError (S : Set I) (f a : C(I → G,ℂ)) :=
  partError μ p S (realPart f) (realPart a) + partError μ p S (imagPart f) (imagPart a)

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem fitError_nonneg (S : Set I) (f a : C(I → G,ℂ)) : 0 ≤ fitError μ p S f a :=
  add_nonneg (mean_square μ D p _) (mean_square μ D p _)

theorem partError_eq {S : Set I} (f : C(I → G,ℝ)) {a : C(I → G,ℝ)}
    (e : Uses Sᶜ a) :
    let R := resample μ D p S f
    partError μ p S f a = (covariance μ D p).pair R R + (mean μ D f)^2 -
      (2 * mean μ D (f*a) - mean μ D (a*a)) := by
  let R := resample μ D p S f
  change mean μ D ((R-a)*(R-a)) = mean μ D (R*R) - mean μ D R * mean μ D R + _ - _
  rw [show (R-a)*(R-a) = R*R - (R*a+R*a) + a*a by ring,map_add,map_sub,map_add]
  unfold R
  rw [← resample_product _ _ p S f e,mean_resample,mean_resample]
  ring

theorem fitError_eq {S : Set I} (f : C(I → G,ℂ)) {a : C(I → G,ℂ)}
    (e : ∀ x y, EqOn x y Sᶜ → a x = a y) :
    fitError μ p S f a = wallVariance μ D p S f + ‖∫ x, f x ∂tilt μ D‖^2 -
      score (tilt μ D) f a := by
  have u : Uses Sᶜ (realPart a) := fun x y j => congrArg Complex.re (e x y j)
  have v : Uses Sᶜ (imagPart a) := fun x y j => congrArg Complex.im (e x y j)
  rw [fitError,partError_eq μ p _ u,partError_eq μ p _ v,score,
    moment_split μ p,moment_split μ p,mean_re μ D p f,mean_im μ D p f,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  dsimp only [wallVariance]
  ring

theorem fit_comparison {S T : Set I} (h : S ⊆ T)
    (f : C(I → G,ℂ)) {a b : C(I → G,ℂ)}
    (e : ∀ x y, EqOn x y Sᶜ → a x = a y) (u : ∀ x y, EqOn x y Tᶜ → b x = b y) :
    wallLoss μ D p S T f ≤ fitError μ p S f a +
      (score (tilt μ D) f a - score (tilt μ D) f b) := by
  have v := fitError_nonneg μ p T f b
  rw [fitError_eq μ p f u] at v
  rw [fitError_eq μ p f e,wallLoss_eq μ D p h]
  linarith only [v]

end
end Theory.WilsonResampling
