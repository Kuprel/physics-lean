import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Normalized single and double angular integrals
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set intervalIntegral

def mean (b : ℝ) (f : ℝ → ℝ) := (∫ x in (0:ℝ)..b, f x)/b
def square (b : ℝ) (F : ℝ × ℝ → ℝ) := mean b fun x => mean b fun y => F (x,y)

variable {b C : ℝ} {f g : ℝ → ℝ} {F G : ℝ × ℝ → ℝ}

theorem mean_add (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean b (fun x => f x + g x) = mean b f + mean b g := by
  rw [mean,integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]
  rfl

theorem mean_sub (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean b (fun x => f x - g x) = mean b f - mean b g := by
  rw [mean,integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),sub_div]
  rfl

theorem mean_mul (b a : ℝ) (f : ℝ → ℝ) :
    mean b (fun x => a*f x) = a*mean b f := by
  rw [mean,integral_const_mul,mean,mul_div_assoc]

theorem mean_bound (hb : 0 < b) (h : ∀ x ∈ Icc 0 b, |f x| ≤ C) : |mean b f| ≤ C := by
  rw [mean,abs_div,abs_of_pos hb,div_le_iff₀ hb]
  have a := norm_integral_le_of_norm_le_const (a := 0) (b := b) (f := f) (C := C)
    fun x hx => h x (uIcc_of_le hb.le ▸ uIoc_subset_uIcc hx)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos hb] using a

theorem mean_cont {X : Type*} [TopologicalSpace X] (b : ℝ) {H : X → ℝ → ℝ}
    (h : Continuous H.uncurry) : Continuous (fun x => mean b (H x)) :=
  (continuous_parametric_intervalIntegral_of_continuous' h 0 b).div_const _

theorem slice_cont (h : Continuous F) (x : ℝ) :
    Continuous (fun y => F (x,y)) := h.comp (continuous_const.prodMk continuous_id)

theorem slices (h : Continuous F) : Continuous (fun x => mean b fun y => F (x,y)) :=
  mean_cont b (H := fun x y => F (x,y)) h

theorem square_add (b : ℝ) (h : Continuous F) (k : Continuous G) :
    square b (fun p => F p+G p) = square b F + square b G := by
  simp only [square,fun x => mean_add b (slice_cont h x) (slice_cont k x),
    mean_add b (slices h) (slices k)]

theorem square_sub (b : ℝ) (h : Continuous F) (k : Continuous G) :
    square b (fun p => F p-G p) = square b F - square b G := by
  simp only [square,fun x => mean_sub b (slice_cont h x) (slice_cont k x),
    mean_sub b (slices h) (slices k)]

theorem square_mul (b a : ℝ) (H : ℝ × ℝ → ℝ) :
    square b (fun p => a*H p) = a*square b H := by
  simp only [square,mean_mul]

theorem square_product (b : ℝ) (f g : ℝ → ℝ) :
    square b (fun p => f p.1 * g p.2) = mean b f * mean b g := by
  simp only [square,mean_mul]
  unfold mean
  rw [integral_mul_const]
  ring

theorem square_bound (hb : 0 < b)
    (h : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |F (x,y)| ≤ C) : |square b F| ≤ C :=
  mean_bound hb fun x hx => mean_bound hb (h x hx)

theorem square_cont (b : ℝ) {H : ℝ → ℝ × ℝ → ℝ} (h : Continuous H.uncurry) :
    Continuous (fun t => square b (H t)) := by
  apply mean_cont b (H := fun t x => mean b fun y => H t (x,y))
  apply mean_cont b (H := fun p : ℝ × ℝ => fun y => H p.1 (p.2,y))
  exact h.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,(p.1.2,p.2))) by fun_prop)


open MeasureTheory in
theorem square_swap (hb : 0 ≤ b) (h : Continuous F) :
    square b F = square b (fun p => F (p.2,p.1)) := by
  have h₁ : Integrable F ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b))) := by
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e := integral_integral_swap (f := fun x y => F (x,y)) h₁
  simp only [square,mean,intervalIntegral.integral_div]
  simp only [integral_of_le hb,e]

end
end Theory.PlaneWave.BES
