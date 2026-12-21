import math.WallMarginal
import math.WallReciprocal
import math.WilsonPrediction

/-!
# An explicit detector from finitely many Haar averages

The polynomial is fixed by a likelihood ratio bound. Its argument
is the marginal density, and the other factor is a weighted first
moment. There is no division by a density depending on the wall.
The global partition function is shared by all averages.
-/
namespace Theory.WallDetector
noncomputable section
set_option autoImplicit false
open MeasureTheory Set WilsonResampling WallMarginal WallReciprocal

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure (I → G)) [IsProbabilityMeasure μ]

def part (D : C(I → G,ℝ)) (A : Set I) (b : ℝ) (n : ℕ)
    (f : C(I → G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun x => weighted μ D A f x * (approx b n).eval (marginal μ D A x),
    (weighted μ D A f).continuous.mul ((approx b n).continuous.comp
      (marginal μ D A).continuous)⟩

def detector (D : C(I → G,ℝ)) (A : Set I) (b : ℝ) (n : ℕ)
    (f : C(I → G,ℂ)) : C(I → G,ℂ) :=
  let r := part μ D A b n (realPart f)
  let i := part μ D A b n (imagPart f)
  ⟨fun x => ⟨r x,i x⟩, Complex.equivRealProdCLM.symm.continuous.comp
    (r.continuous.prodMk i.continuous)⟩

variable [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} {A : Set I} {b : ℝ} {n : ℕ}

theorem visible (D : C(I → G,ℝ)) (A : Set I) (b : ℝ) (n : ℕ)
    (f : C(I → G,ℝ)) : Uses Aᶜᶜ (part μ D A b n f) := by
  intro x y h
  simp only [part,weighted,marginal,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
    prior_outside μ Aᶜ (D*f) x y h,prior_outside μ Aᶜ D x y h]

theorem reads (D : C(I → G,ℝ)) (A : Set I) (b : ℝ) (n : ℕ)
    (f : C(I → G,ℂ)) (x y : I → G) (h : EqOn x y A) :
    detector μ D A b n f x = detector μ D A b n f y := by
  have a : EqOn x y Aᶜᶜ := by simpa only [compl_compl]
  exact Complex.ext (visible μ D A b n _ x y a) (visible μ D A b n _ x y a)

variable [μ.IsMulLeftInvariant] (hd : ∀ x, 0 < D x)
  (r : Ratio D A b) (p : 0 < b) (k : b ≤ n)

include hd r p k in
theorem point_error (f : C(I → G,ℝ)) (x : I → G) :
    9 * (resample μ D hd Aᶜ f x - part μ D A b n f x)^2 ≤ (resample μ D hd Aᶜ f x)^2 := by
  obtain ⟨l,u⟩ := bounds μ hd r x
  have e := error p l u k
  have h := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at h
  let t := resample μ D hd Aᶜ f x
  have eq : t - part μ D A b n f x =
      (1 - marginal μ D A x * (approx b n).eval (marginal μ D A x)) * t := by
    simp only [part,ContinuousMap.coe_mk,weighted_eq μ hd,ContinuousMap.mul_apply,t]
    ring
  change 9 * (t - _)^2 ≤ t^2
  rw [eq,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

omit [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] in
include hd in
theorem weighted_le {f g : C(I → G,ℝ)} (l : ∀ x, f x ≤ g x) : mean μ D f ≤ mean μ D g := by
  refine div_le_div_of_nonneg_right (integral_mono (int_cont μ (D*f)) (int_cont μ (D*g)) ?_)
    (partition_pos μ D hd).le
  exact fun x => mul_le_mul_of_nonneg_left (l x) (hd x).le

include hd r p k in
theorem one_loss (f : C(I → G,ℝ)) :
    let R := resample μ D hd Aᶜ f
    9 * partError μ hd Aᶜ f (part μ D A b n f) ≤ mean μ D (R*R) := by
  let d := resample μ D hd Aᶜ f - part μ D A b n f
  change 9 * mean μ D (d*d) ≤ _
  rw [← smul_eq_mul,← map_smul]
  apply weighted_le μ hd
  intro x
  simpa only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,d,sq] using point_error μ hd r p k f x

theorem total (hd : ∀ x, 0 < D x) (A : Set I) (f : C(I → G,ℂ)) :
    let R := resample μ D hd Aᶜ
    wallVariance μ D hd Aᶜ f + ‖∫ x, f x ∂tilt μ D‖^2 =
      mean μ D (R (realPart f) * R (realPart f)) +
        mean μ D (R (imagPart f) * R (imagPart f)) := by
  let R := resample μ D hd Aᶜ
  let a := WilsonResampling.realPart f
  let c := imagPart f
  change (mean μ D (R a * R a) - mean μ D (R a) * mean μ D (R a) +
    (mean μ D (R c * R c) - mean μ D (R c) * mean μ D (R c))) + _ = _
  have s := mean_resample μ D hd Aᶜ a
  have t := mean_resample μ D hd Aᶜ c
  change mean μ D (R a) = mean μ D a at s
  change mean μ D (R c) = mean μ D c at t
  rw [s,t,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← mean_re μ D hd,← mean_im μ D hd]
  dsimp only [R,a,c]
  ring

include hd r p k in
theorem certified (f : C(I → G,ℂ)) :
    let opt := wallVariance μ D hd Aᶜ f + ‖∫ x, f x ∂tilt μ D‖^2
    let q := score (tilt μ D) f (detector μ D A b n f)
    8 * opt ≤ 9 * q ∧ q ≤ opt := by
  have a := one_loss μ hd r p k (realPart f)
  have c := one_loss μ hd r p k (imagPart f)
  have u : 9 * fitError μ hd Aᶜ f (detector μ D A b n f) ≤
      wallVariance μ D hd Aᶜ f + ‖∫ x, f x ∂tilt μ D‖^2 := by
    rw [total,fitError,mul_add]
    exact add_le_add a c
  have v := fitError_nonneg μ hd Aᶜ f (detector μ D A b n f)
  have d := fitError_eq μ hd (S := Aᶜ) f (a := detector μ D A b n f)
    (by simpa only [compl_compl] using reads μ D A b n f)
  rw [d] at u v
  dsimp only
  constructor <;> linarith

end
end Theory.WallDetector
