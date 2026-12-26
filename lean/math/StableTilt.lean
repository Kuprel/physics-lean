import Mathlib
import math.Irreducible

/-!
# Differentiating a stable Gibbs weight

The coupling belongs to the closed positive half-line. Stability gives an
integrable majorant for the difference quotients on every bounded
coupling interval, including the free endpoint. The stability constant
here may depend on both cutoffs.
-/
namespace Theory.StableTilt
open MeasureTheory Filter Topology Real Set
open scoped ENNReal
noncomputable section

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E]
  {μ : Measure E} {f g V : E → ℝ}

structure Observable (μ : Measure E) (f : E → ℝ) : Prop where
  cont : Continuous f
  lp : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

namespace Observable
theorem int [IsProbabilityMeasure μ] (hf : Observable μ f) : Integrable f μ :=
  (hf.lp 1 (by simp)).integrable le_rfl

theorem const (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    Observable μ (fun _ => a) := ⟨continuous_const,fun _ _ => memLp_const _⟩

theorem add (hf : Observable μ f) (hg : Observable μ g) :
    Observable μ (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont,fun p hp => (hf.lp p hp).add (hg.lp p hp)⟩

theorem sub (hf : Observable μ f) (hg : Observable μ g) :
    Observable μ (fun x => f x - g x) :=
  ⟨hf.cont.sub hg.cont,fun p hp => (hf.lp p hp).sub (hg.lp p hp)⟩

theorem mul (hf : Observable μ f) (hg : Observable μ g) :
    Observable μ (fun x => f x * g x) := by
  refine ⟨hf.cont.mul hg.cont,fun p hp => ?_⟩
  have ht : (2*p).HolderTriple (2*p) p := by
    constructor
    rw [← two_mul,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  have h2 : 2*p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  exact (hf.lp _ h2).fun_mul (r := p) (hg.lp _ h2)

theorem pow [IsProbabilityMeasure μ] (hf : Observable μ f) (n : ℕ) : Observable μ (fun x => f x^n) := by
  induction n with
  | zero => simpa using const μ 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type} [Fintype ι] {F : ι → E → ℝ} (h : ∀ i, Observable μ (F i)) :
    Observable μ (fun x => ∑ i, F i x) :=
  ⟨continuous_finsetSum _ fun i _ => (h i).cont,
   fun p hp => memLp_finsetSum _ fun i _ => (h i).lp p hp⟩
end Observable

structure Stable (μ : Measure E) (V : E → ℝ) : Prop extends Observable μ V where
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, -B ≤ V x

def raw (μ : Measure E) (V f : E → ℝ) (t : ℝ) := ∫ x, f x * exp (-t * V x) ∂μ

def mean (μ : Measure E) (V f : E → ℝ) (t : ℝ) :=
  raw μ V f t / raw μ V (fun _ => 1) t

namespace Stable
variable [BorelSpace E] [IsProbabilityMeasure μ] (hv : Stable μ V) (hf : Observable μ f) {t : ℝ}

private theorem envelope {u T b v : ℝ} (hu : u ∈ Icc 0 T) (hb : 0 ≤ b) (h : -b ≤ v) :
    exp (-u*v) ≤ exp (T*b) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hu.1, mul_le_mul_of_nonneg_right hu.2 hb]

include hv hf in
theorem weighted (ht : 0 ≤ t) :
    Integrable (fun x => f x * exp (-t*V x)) μ := by
  obtain ⟨b,hb,h⟩ := hv.bound
  apply (hf.int.norm.mul_const (exp (t*b))).mono'
  · have := hv.cont
    have := hf.cont
    fun_prop
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (envelope ⟨ht,le_rfl⟩ hb (h x)) (norm_nonneg _)

include hv in
theorem partition (ht : 0 ≤ t) : 0 < raw μ V (fun _ => 1) t := by
  have h := hv.weighted (Observable.const μ 1) ht
  refine (integral_pos_iff_support_of_nonneg (fun x => by simp; positivity) h).2 ?_
  simp [Function.support,Real.exp_ne_zero]

include hv hf in
theorem derivative (ht : 0 ≤ t) :
    HasDerivWithinAt (raw μ V f) (-raw μ V (fun x => f x * V x) t) (Ici 0) t := by
  obtain ⟨b,hb,h⟩ := hv.bound
  let T := t+1
  let F := fun s x => f x * exp (-s*V x)
  let G := fun s x => -(f x * V x * exp (-s*V x))
  let C := fun x => ‖f x * V x‖ * exp (T*b)
  have cf := hf.cont
  have cv := hv.cont
  have d (x : E) (s : ℝ) : HasDerivAt (fun u => F u x) (G s x) s := by
    have q := ((((hasDerivAt_id' s).neg).mul_const (V x)).exp).const_mul (f x)
    convert q using 1 <;> try rfl
    simp only [G,Pi.neg_apply]
    ring
  have major (x : E) (u : ℝ) (hu : u ∈ Icc 0 T) : ‖G u x‖ ≤ C x := by
    unfold G C
    rw [norm_neg,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (envelope hu hb (h x)) (norm_nonneg _)
  let L := 𝓝[Ici 0 \ {t}] t
  have e : ∀ᶠ u in L, u ∈ Icc 0 T ∧ u ≠ t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show t < T by unfold T; linarith))] with u hu hu'
    exact ⟨⟨hu.1,le_of_lt hu'⟩,hu.2⟩
  have lim : Tendsto (fun u => ∫ x, slope (fun s => F s x) t u ∂μ) L (𝓝 (∫ x, G t x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence C ?_ ?_
      ((hf.mul hv.toObservable).int.norm.mul_const _) ?_
    · filter_upwards with u
      simp only [slope_def_field,F]
      fun_prop
    · filter_upwards [e] with u hu
      filter_upwards with x
      have q := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (d x s).hasDerivWithinAt) (major x)
        (show t ∈ Icc 0 T from ⟨ht,by unfold T; linarith⟩) hu.1
      rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu.2))]
      exact q
    · filter_upwards with x
      exact (d x t).tendsto_slope.mono_left (nhdsWithin_mono t (fun _ hu => hu.2))
  rw [hasDerivWithinAt_iff_tendsto_slope,show -raw μ V (fun x => f x * V x) t =
      ∫ x, G t x ∂μ by unfold G raw; rw [integral_neg]]
  refine lim.congr' ?_
  filter_upwards [e] with u hu
  simp only [slope_def_field,F,integral_div]
  rw [integral_sub (hv.weighted hf hu.1.1) (hv.weighted hf ht)]
  rfl

include hv hf in
theorem response (ht : 0 ≤ t) :
    HasDerivWithinAt (mean μ V f)
      (mean μ V f t * mean μ V V t - mean μ V (fun x => f x * V x) t) (Ici 0) t := by
  have hp := (hv.partition ht).ne'
  have d := (hv.derivative hf ht).div (hv.derivative (Observable.const μ 1) ht) hp
  convert d using 1 <;> try rfl
  unfold mean
  simp only [one_mul]
  field_simp
  ring

end Stable

omit [TopologicalSpace E] in
theorem at_zero (μ : Measure E) [IsProbabilityMeasure μ] (V f : E → ℝ) :
    mean μ V f 0 = ∫ x, f x ∂μ := by
  simp [mean,raw]

theorem linear [BorelSpace E] [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (hv : Stable μ V) {t : ℝ} (ht : 0 ≤ t) (w : ι → ℝ)
    {F : ι → E → ℝ} (h : ∀ i, Observable μ (F i)) :
    mean μ V (fun x => ∑ i, w i * F i x) t = ∑ i, w i * mean μ V (F i) t := by
  have p (x : E) : (∑ i, w i * F i x) * exp (-t*V x) =
      ∑ i, w i * (F i x * exp (-t*V x)) := by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
  unfold mean raw
  simp_rw [p]
  rw [integral_finsetSum _ (fun i _ => (hv.weighted (h i) ht).const_mul _),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,mul_div_assoc]

end
end Theory.StableTilt
