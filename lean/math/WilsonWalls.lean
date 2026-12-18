import math.WilsonResampling
import math.WilsonHankel
import math.WilsonClustering

/-!
# From reflection positivity to a variance on the separating walls

Conditional averaging on a half-volume removes all dependence on its
interior. If reflection preserves the law and fixes the wall variables,
the reflected square of an observable is the squared norm of its
conditional mean. Subtracting the squared mean gives the ordinary
variance. All statements here include complex observables.
-/

set_option autoImplicit false

namespace Theory.WilsonPairing
open Set MeasureTheory WilsonHankel
noncomputable section
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
   (μ : Measure X) [IsFiniteMeasure μ] (θ : C(X,X))

def reflect (f g : C(X,ℂ)) : ℝ := (∫ x, star (f (θ x)) * g x ∂μ).re

theorem prod_int (f g : C(X,ℂ)) : Integrable (fun x => star (f (θ x)) * g x) μ :=
  (((f.continuous.comp θ.continuous).star).mul g.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sub_left (f g k : C(X,ℂ)) : reflect μ θ (f-g) k = reflect μ θ f k - reflect μ θ g k := by
  simp only [reflect,ContinuousMap.sub_apply,star_sub,sub_mul,
    integral_sub (prod_int μ θ f k) (prod_int μ θ g k),Complex.sub_re]

theorem sub_right (f g k : C(X,ℂ)) : reflect μ θ f (g-k) = reflect μ θ f g - reflect μ θ f k := by
  simp only [reflect,ContinuousMap.sub_apply,mul_sub,
    integral_sub (prod_int μ θ f g) (prod_int μ θ f k),Complex.sub_re]

theorem scale_left (a : ℝ) (f g : C(X,ℂ)) :
    reflect μ θ (a • f) g = a * reflect μ θ f g := by
  have r (x : X) : star ((a • f) (θ x)) * g x = (a:ℂ)*(star (f (θ x))*g x) := by
    rw [ContinuousMap.smul_apply,Complex.real_smul,star_mul',Complex.star_def,
      Complex.conj_ofReal,mul_assoc]
  simp only [reflect,r,integral_const_mul,Complex.re_ofReal_mul]

theorem scale_right (a : ℝ) (f g : C(X,ℂ)) :
    reflect μ θ f (a • g) = a * reflect μ θ f g := by
  have r (x : X) : star (f (θ x)) * (a • g) x = (a:ℂ)*(star (f (θ x))*g x) := by
    rw [ContinuousMap.smul_apply,Complex.real_smul,mul_left_comm]
  simp only [reflect,r,integral_const_mul,Complex.re_ofReal_mul]

theorem test_eq (a : ℝ) (f g j k : C(X,ℂ)) :
    test (reflect μ θ) a f g j k =
      reflect μ θ (f-g-a • (j-k)) (f-g-a • (j-k)) := by
  simp only [test,quadratic,cross,sub_left,sub_right,scale_left,scale_right]
  ring

theorem realize {Y : Type*} (R : Y → C(X,ℂ)) (a : ℝ) (f g j k : Y) :
    test (fun u v => reflect μ θ (R u) (R v)) a f g j k =
      reflect μ θ (R f-R g-a • (R j-R k)) (R f-R g-a • (R j-R k)) :=
  test_eq μ θ a (R f) (R g) (R j) (R k)

end
end Theory.WilsonPairing

namespace Theory.WilsonResampling
open Real Filter Topology Set MeasureTheory WilsonChebyshev
noncomputable section
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) {H W : Set I} {θ : C(I → G,I → G)}

omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The intersection of two sets of supporting links is still a support.
Configurations admit arbitrary coordinate replacements. -/
theorem Uses.intersection {A B : Set I} {f : C(I → G,ℝ)} (u : Uses A f) (v : Uses B f) :
    Uses (A ∩ B) f := by
  intro x y e
  let w := fun i => if i ∈ A then x i else y i
  have a : EqOn x w A := fun i hi => (if_pos hi).symm
  have b : EqOn w y B := by
    intro i j
    by_cases h : i ∈ A
    · exact (show w i = x i from if_pos h).trans (e ⟨h,j⟩)
    exact if_neg h
  exact (u x w a).trans (v w y b)

omit [μ.IsMulLeftInvariant] in
theorem wall_projection (h : LocalRatio D H (H ∪ W))
    {f : C(I → G,ℝ)} (u : Uses (H ∪ W) f) :
    Uses W (resample μ D hd H f) := by
  have a := resample_local μ D hd Subset.rfl h u
  have b := resample_outside μ D hd H f
  exact Uses.mono (Uses.intersection a b) (fun _ e => e.1.resolve_left e.2)

theorem mean_condition (A : Set I) (f : C(I → G,ℝ)) {g : C(I → G,ℝ)} (e : Uses Aᶜ g) :
    mean μ D (f*g) = mean μ D (resample μ D hd A f*g) := by
  rw [← resample_product μ D hd A f e,mean_resample]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) {H W : Set I} {θ : C(I → G,I → G)}

/-- The two halves never interact directly. Integration over the
interior reduces the reflected form to the ordinary norm of a function
of the separating walls. -/
theorem reflected_mean (l : LocalRatio D H (H ∪ W)) (o : W ⊆ Hᶜ)
    (fixed : ∀ x, EqOn (θ x) x W) (inv : ∀ x, θ (θ x) = x)
    (symm : ∀ g : C(I → G,ℝ), mean μ D (g.comp θ) = mean μ D g)
    {f : C(I → G,ℝ)} (u : Uses (H ∪ W) f) (v : Uses Hᶜ (f.comp θ)) :
    mean μ D (f * f.comp θ) = mean μ D (resample μ D hd H f * resample μ D hd H f) := by
  let R := resample μ D hd H f
  have w : Uses W R := wall_projection μ D hd l u
  have e : (R * f.comp θ).comp θ = f*R := by
    ext x
    simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply,inv,w _ x (fixed x),mul_comm]
  calc
    _ = mean μ D (R * f.comp θ) := mean_condition μ D hd H f v
    _ = mean μ D (f*R) := by rw [← symm (R * f.comp θ),e]
    _ = _ := mean_condition μ D hd H f (Uses.mono w o)

include hd in
theorem reflected_nonneg (l : LocalRatio D H (H ∪ W)) (o : W ⊆ Hᶜ)
    (fixed : ∀ x, EqOn (θ x) x W) (inv : ∀ x, θ (θ x) = x)
    (symm : ∀ g : C(I → G,ℝ), mean μ D (g.comp θ) = mean μ D g)
    {f : C(I → G,ℝ)} (u : Uses (H ∪ W) f) (v : Uses Hᶜ (f.comp θ)) :
    0 ≤ mean μ D (f * f.comp θ) := by
  rw [reflected_mean μ D hd l o fixed inv symm u v]
  exact mean_square μ D hd _

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

/-- Tilt and normalize the product prior. -/
def tilt : Measure (I → G) :=
  μ.withDensity (fun x => ENNReal.ofReal (D x / ∫ y, D y ∂μ))

include hd in
theorem integral_tilt (f : C(I → G,ℝ)) : (∫ x, f x ∂tilt μ D) = mean μ D f := by
  let Z := ∫ x, D x ∂μ
  have a (x) : 0 ≤ D x / Z := div_nonneg (hd x).le (partition_pos μ D hd).le
  have m : Measurable (fun x => ENNReal.ofReal (D x / Z)) :=
    (D.continuous.div_const Z).measurable.ennreal_ofReal
  change (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (D x / Z)))) =
    (∫ x, D x * f x ∂μ) / Z
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a _),smul_eq_mul,div_mul_eq_mul_div,integral_div]

include hd in
theorem tilt_prob : IsProbabilityMeasure (tilt μ D) := by
  let Z := ∫ x, D x ∂μ
  have a : 0 < Z := partition_pos μ D hd
  have c : Continuous (fun x => D x / Z) := D.continuous.div_const _
  have j : Integrable (fun x => D x / Z) μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun x => div_nonneg (hd x).le a.le),
    integral_div,div_self a.ne',ENNReal.ofReal_one]

theorem tilt_invariant (θ : C(I → G,I → G)) (m : MeasurePreserving θ μ μ)
    (e : ∀ x, D (θ x) = D x) (f : C(I → G,ℝ)) : mean μ D (f.comp θ) = mean μ D f := by
  have w := integral_map (μ := μ) m.measurable.aemeasurable (D*f).continuous.aestronglyMeasurable
  rw [m.map_eq] at w
  simp only [ContinuousMap.mul_apply,e] at w
  change ((∫ x, D x * f (θ x) ∂μ) / (∫ x, D x ∂μ)) = (∫ x, D x * f x ∂μ) / (∫ x, D x ∂μ)
  rw [w]

end

section
variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [T2Space G] [SecondCountableTopology G] in
theorem inv_haar : ν.IsInvInvariant := by
  have := WilsonLocal.haar_right ν
  have : IsProbabilityMeasure ν.inv :=
    Measure.isProbabilityMeasure_map (measurable_inv (G := G)).aemeasurable
  have : ν.inv.IsHaarMeasure := by constructor
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def rearrange (e : I ≃ I) (x : I → G) (i : I) := x (e i)

theorem rearrange_haar (e : I ≃ I) :
    MeasurePreserving (rearrange (G := G) e) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : I => G) (fun _ => ν) e.symm
  have eq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => G) e.symm) = rearrange e := by
    funext x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    simp [rearrange,MeasurableEquiv.coe_piCongrLeft]
  rw [eq] at h
  exact h

theorem reverse_haar (A : Set I) :
    MeasurePreserving (fun x : I → G => fun i => if i ∈ A then (x i)⁻¹ else x i)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have := inv_haar ν
  let f : I → G → G := fun i x => if i ∈ A then x⁻¹ else x
  have m (i) : MeasurePreserving (f i) ν ν := by
    by_cases g : i ∈ A
    · simp only [f,if_pos g]; exact Measure.measurePreserving_inv ν
    · simp only [f,if_neg g]; exact MeasurePreserving.id _
  exact measurePreserving_pi (fun _ => ν) (fun _ => ν) (f := f) m

end

section
variable (μ : Measure (I → G)) (D : C(I → G,ℝ))

theorem tilt_preserving (θ : C(I → G,I → G)) (m : MeasurePreserving θ μ μ)
    (e : ∀ x, D (θ x) = D x) : MeasurePreserving θ (tilt μ D) (tilt μ D) := by
  let d := fun x => ENNReal.ofReal (D x / ∫ y, D y ∂μ)
  have md : Measurable d := (D.continuous.div_const _).measurable.ennreal_ofReal
  refine ⟨m.measurable,?_⟩
  ext s hs
  have a := lintegral_map (μ := μ) (md.indicator hs) m.measurable
  rw [m.map_eq] at a
  rw [Measure.map_apply m.measurable hs,tilt,withDensity_apply _ (m.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (m.measurable hs),← lintegral_indicator hs]
  refine Eq.trans ?_ a.symm
  apply lintegral_congr
  intro x
  by_cases z : θ x ∈ s
  · simp only [d,indicator_of_mem z,indicator_of_mem (mem_preimage.mpr z),e]
  · simp only [indicator_of_notMem z,indicator_of_notMem (show x ∉ θ ⁻¹' s from z)]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) {H W : Set I} {θ : C(I → G,I → G)}
open WilsonPairing

def realPart (f : C(I → G,ℂ)) : C(I → G,ℝ) :=
  ⟨fun x => (f x).re,Complex.continuous_re.comp f.continuous⟩

def imagPart (f : C(I → G,ℂ)) : C(I → G,ℝ) :=
  ⟨fun x => (f x).im,Complex.continuous_im.comp f.continuous⟩

/-- Use the complex observable directly. The two terms are the
ordinary real variances of its two conditional means. -/
def wallVariance (H : Set I) (f : C(I → G,ℂ)) : ℝ :=
  let R := resample μ D hd H
  let p := covariance μ D hd
  p.pair (R (realPart f)) (R (realPart f)) + p.pair (R (imagPart f)) (R (imagPart f))

theorem reflected_variance (l : LocalRatio D H (H ∪ W)) (o : W ⊆ Hᶜ)
    (fixed : ∀ x, EqOn (θ x) x W) (inv : ∀ x, θ (θ x) = x)
    (symm : ∀ g : C(I → G,ℝ), mean μ D (g.comp θ) = mean μ D g)
    {f : C(I → G,ℝ)} (u : Uses (H ∪ W) f) (v : Uses Hᶜ (f.comp θ)) :
    let R := resample μ D hd H
    let p := covariance μ D hd
    mean μ D (f * f.comp θ) = p.pair (R f) (R f) + (mean μ D f)^2 := by
  let x := resample μ D hd H f
  change _ = (mean μ D (x*x) - mean μ D x * mean μ D x) + _
  have t : mean μ D x = mean μ D f := mean_resample μ D hd H f
  rw [reflected_mean μ D hd l o fixed inv symm u v,t,sq,sub_add_cancel]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) {H W : Set I} {θ : C(I → G,I → G)}
open WilsonPairing

include hd in
theorem mean_re (f : C(I → G,ℂ)) :
    mean μ D (realPart f) = (∫ x, f x ∂tilt μ D).re := by
  have := tilt_prob μ D hd
  rw [← integral_tilt μ D hd]
  exact integral_re (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

include hd in
theorem mean_im (f : C(I → G,ℂ)) :
    mean μ D (imagPart f) = (∫ x, f x ∂tilt μ D).im := by
  have := tilt_prob μ D hd
  rw [← integral_tilt μ D hd]
  exact integral_im (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

include hd in
theorem reflect_eq (θ : C(I → G,I → G)) (f : C(I → G,ℂ)) :
    WilsonPairing.reflect (tilt μ D) θ f f =
      mean μ D (realPart f * (realPart f).comp θ) +
        mean μ D (imagPart f * (imagPart f).comp θ) := by
  have := tilt_prob μ D hd
  rw [← map_add,← integral_tilt μ D hd,WilsonPairing.reflect,
    ← RCLike.re_eq_complex_re, ← integral_re (WilsonPairing.prod_int (tilt μ D) θ f f),
    RCLike.re_eq_complex_re]
  simp only [realPart,imagPart,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add,mul_comm]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) {H W : Set I} {θ : C(I → G,I → G)}
open WilsonPairing

theorem wall_formula (l : LocalRatio D H (H ∪ W)) (o : W ⊆ Hᶜ)
    (fixed : ∀ x, EqOn (θ x) x W) (inv : ∀ x, θ (θ x) = x)
    (symm : ∀ g : C(I → G,ℝ), mean μ D (g.comp θ) = mean μ D g)
    (f : C(I → G,ℂ))
    (u : ∀ x y, EqOn x y (H ∪ W) → f x = f y)
    (v : ∀ x y, EqOn x y Hᶜ → f (θ x) = f (θ y)) :
    WilsonPairing.reflect (tilt μ D) θ f f =
      wallVariance μ D hd H f + ‖∫ x, f x ∂tilt μ D‖^2 := by
  have a : Uses (H ∪ W) (realPart f) := fun x y e => congrArg Complex.re (u x y e)
  have b : Uses (H ∪ W) (imagPart f) := fun x y e => congrArg Complex.im (u x y e)
  have a' : Uses Hᶜ ((realPart f).comp θ) := fun x y e => congrArg Complex.re (v x y e)
  have b' : Uses Hᶜ ((imagPart f).comp θ) := fun x y e => congrArg Complex.im (v x y e)
  rw [reflect_eq μ D hd,reflected_variance μ D hd l o fixed inv symm a a',
    reflected_variance μ D hd l o fixed inv symm b b',mean_re μ D hd,mean_im μ D hd,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,wallVariance]
  ring

include hd in
theorem reflected_complex (l : LocalRatio D H (H ∪ W)) (o : W ⊆ Hᶜ)
    (fixed : ∀ x, EqOn (θ x) x W) (inv : ∀ x, θ (θ x) = x)
    (symm : ∀ g : C(I → G,ℝ), mean μ D (g.comp θ) = mean μ D g)
    (f : C(I → G,ℂ))
    (u : ∀ x y, EqOn x y (H ∪ W) → f x = f y)
    (v : ∀ x y, EqOn x y Hᶜ → f (θ x) = f (θ y)) :
    0 ≤ WilsonPairing.reflect (tilt μ D) θ f f := by
  rw [wall_formula μ D hd l o fixed inv symm f u v]
  exact add_nonneg (add_nonneg ((covariance μ D hd).nonneg _) ((covariance μ D hd).nonneg _))
    (sq_nonneg _)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

theorem wall_zero (A : Set I) : wallVariance μ D hd A 0 = 0 := by
  have z : realPart (0 : C(I → G,ℂ)) = 0 := by ext x; rfl
  have w : imagPart (0 : C(I → G,ℂ)) = 0 := by ext x; rfl
  simp only [wallVariance,z,w,map_zero,LinearMap.zero_apply,zero_add]

theorem wall_sum (A : Set I) (x y : C(I → G,ℂ)) :
    wallVariance μ D hd A (x+y) ≤ 2 * (wallVariance μ D hd A x + wallVariance μ D hd A y) := by
  let p := covariance μ D hd
  let R := resample μ D hd A
  have v (f g : C(I → G,ℝ)) : p.pair (R (f+g)) (R (f+g)) ≤
      2 * (p.pair (R f) (R f) + p.pair (R g) (R g)) := by
    have h := p.nonneg (R f - R g)
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h ⊢
    linarith only [h]
  simp only [wallVariance,
    show realPart (x+y) = realPart x + realPart y by ext; rfl,
    show imagPart (x+y) = imagPart x + imagPart y by ext; rfl]
  linarith only [v (realPart x) (realPart y),v (imagPart x) (imagPart y)]

theorem wall_scale (A : Set I) (x : C(I → G,ℂ)) (z : ℂ) :
    wallVariance μ D hd A (z • x) = ‖z‖^2 * wallVariance μ D hd A x := by
  have r : realPart (z • x) = z.re • realPart x - z.im • imagPart x := by
    ext t
    exact Complex.mul_re z (x t)
  have i : imagPart (z • x) = z.re • imagPart x + z.im • realPart x := by
    ext t
    exact Complex.mul_im z (x t)
  simp only [wallVariance,r,i,map_sub,map_smul,map_add,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

/-- The variance lost by averaging an already conditioned observable
over a larger region. This only compares two conditional means. -/
def blockLoss (A B : Set I) (f : C(I → G,ℝ)) :=
  let R := resample μ D hd
  let p := covariance μ D hd
  let x := R A f
  p.pair (x - R B x) (x - R B x)

theorem blockLoss_eq {A B : Set I} (e : A ⊆ B) (f : C(I → G,ℝ)) :
    let R := resample μ D hd
    let p := covariance μ D hd
    blockLoss μ D hd A B f = p.pair (R A f) (R A f) - p.pair (R B f) (R B f) := by
  dsimp only [blockLoss]
  rw [Form.projection_cost (orthogonal μ D hd B),resample_nested μ D hd e]

def wallLoss (A B : Set I) (f : C(I → G,ℂ)) :=
  blockLoss μ D hd A B (realPart f) + blockLoss μ D hd A B (imagPart f)

theorem wallLoss_eq {A B : Set I} (e : A ⊆ B) (f : C(I → G,ℂ)) :
    wallLoss μ D hd A B f = wallVariance μ D hd A f - wallVariance μ D hd B f := by
  simp only [wallLoss,blockLoss_eq μ D hd e,wallVariance]
  ring

theorem wallLoss_nonneg (A B : Set I) (f : C(I → G,ℂ)) :
    0 ≤ wallLoss μ D hd A B f :=
  add_nonneg ((covariance μ D hd).nonneg _) ((covariance μ D hd).nonneg _)

theorem wallLoss_le {A B : Set I} (e : A ⊆ B) (f : C(I → G,ℂ)) :
    wallLoss μ D hd A B f ≤ wallVariance μ D hd A f := by
  rw [wallLoss_eq μ D hd e]
  exact sub_le_self _ (add_nonneg ((covariance μ D hd).nonneg _) ((covariance μ D hd).nonneg _))

/-- When the two extensions remove different fractions of the
variance, the remaining ratio is explicit. -/
theorem loss_ratio (A B : Set I) (f : C(I → G,ℂ)) {a b : ℝ}
    (hb : b < 1)
    (l : a * wallVariance μ D hd A f ≤ wallLoss μ D hd A (A ∪ B) f)
    (u : wallLoss μ D hd B (A ∪ B) f ≤ b * wallVariance μ D hd B f) :
    wallVariance μ D hd B f ≤ (1-a)/(1-b) * wallVariance μ D hd A f := by
  rw [wallLoss_eq μ D hd subset_union_left] at l
  rw [wallLoss_eq μ D hd subset_union_right] at u
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb)]
  linarith only [l,u]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

variable (σ : I ≃ I) (T : C(I → G,I → G))

theorem mask_change (a : ∀ x i, T x i = x (σ i)) (A : Set I) (z x : I → G) :
    T (mask A z*x) = mask (σ ⁻¹' A) (T z) * T x := by
  funext i
  simp only [a,Pi.mul_apply,mask,mem_preimage]

theorem prior_change (a : ∀ x i, T x i = x (σ i)) (t : MeasurePreserving T μ μ)
    (A : Set I) (f : C(I → G,ℝ)) (x : I → G) :
    prior μ A (f.comp T) x = prior μ (σ ⁻¹' A) f (T x) := by
  have j : Continuous (fun z => f (mask (σ ⁻¹' A) z * T x)) :=
    f.continuous.comp ((mask_continuous _).mul continuous_const)
  have u := integral_map (μ := μ) t.measurable.aemeasurable j.aestronglyMeasurable
  rw [t.map_eq] at u
  simp only [prior_apply,ContinuousMap.comp_apply,mask_change σ T a]
  exact u.symm

theorem resample_change (a : ∀ x i, T x i = x (σ i)) (t : MeasurePreserving T μ μ)
    (d : ∀ x, D (T x) = D x) (A : Set I) (f : C(I → G,ℝ)) :
    resample μ D hd A (f.comp T) = (resample μ D hd (σ ⁻¹' A) f).comp T := by
  have z : D * f.comp T = (D*f).comp T := by
    ext x
    simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply,d]
  have r (x : I → G) : prior μ A D x = prior μ (σ ⁻¹' A) D (T x) := by
    have u := prior_change μ σ T a t A D x
    rwa [show D.comp T = D from ContinuousMap.ext d] at u
  ext x
  rw [ContinuousMap.comp_apply,resample_apply,resample_apply,z,prior_change μ σ T a t,r]

theorem variance_change (t : MeasurePreserving T μ μ) (d : ∀ x, D (T x) = D x)
    (f : C(I → G,ℝ)) :
    let p := covariance μ D hd
    p.pair (f.comp T) (f.comp T) = p.pair f f := by
  have h := tilt_invariant μ D T t d
  change mean μ D (f.comp T * f.comp T) - mean μ D (f.comp T) * mean μ D (f.comp T) =
    mean μ D (f*f) - mean μ D f * mean μ D f
  rw [show f.comp T * f.comp T = (f*f).comp T from rfl,h,h]

theorem wall_change (a : ∀ x i, T x i = x (σ i)) (t : MeasurePreserving T μ μ)
    (d : ∀ x, D (T x) = D x) (A : Set I) (f : C(I → G,ℂ)) :
    wallVariance μ D hd A (f.comp T) = wallVariance μ D hd (σ ⁻¹' A) f := by
  simp only [wallVariance,show realPart (f.comp T) = (realPart f).comp T from rfl,
    show imagPart (f.comp T) = (imagPart f).comp T from rfl,
    resample_change μ D hd σ T a t d,variance_change μ D hd T t d]

end

end
end Theory.WilsonResampling
