import Mathlib
import math.Irreducible

/-!
# Time ordering with an integrated norm estimate

Later factors act on the left for forward evolution. Use oriented
integrals so the estimates work on both sides of the initial time.
No uniform bound outside the time interval of interest is required.
-/
namespace Theory.Dyson
noncomputable section
open MeasureTheory Filter Topology Set intervalIntegral
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : ℝ → A} (a : ℝ)

def term (L : ℝ → A) (a : ℝ) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ u in a..t, L u * term L a n u

def mass (L : ℝ → A) (a t : ℝ) := ∫ u in a..t, ‖L u‖

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem mass_rate (h : Continuous L) (t : ℝ) : HasDerivAt (mass L a) ‖L t‖ t :=
  integral_hasDerivAt_right (h.norm.intervalIntegrable _ _) (h.norm.stronglyMeasurableAtFilter _ _)
    h.norm.continuousAt

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem mass_cont (h : Continuous L) : Continuous (mass L a) :=
  continuous_iff_continuousAt.mpr (fun t => (mass_rate a h t).continuousAt)

theorem term_cont (h : Continuous L) (n : ℕ) : Continuous (term L a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := h.mul ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (integral_hasDerivAt_right (hc.intervalIntegrable a t)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

theorem term_rate (h : Continuous L) (n : ℕ) (t : ℝ) :
    HasDerivAt (term L a (n+1)) (L t * term L a n t) t := by
  have hc := h.mul (term_cont a h n)
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem primitive (h : Continuous L) (n : ℕ) (s x : ℝ) :
    HasDerivAt (fun t => (s * mass L a t)^(n+1) / (n+1).factorial)
      (s * (‖L x‖ * ((s * mass L a x)^n / n.factorial))) x := by
  apply ((((mass_rate a h x).const_mul s).pow (n+1)).div_const _).congr_deriv
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp


omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem integrate_bound (h : Continuous L) (n : ℕ) (t : ℝ) :
    |∫ u in a..t, ‖L u‖ * (|mass L a u|^n / n.factorial)| =
      |mass L a t|^(n+1) / (n+1).factorial := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ u ∈ uIcc a t, |mass L a u| = s * mass L a u := by
    rcases le_total a t with ha|ha
    · refine ⟨1,abs_one,fun u hu => ?_⟩
      rw [uIcc_of_le ha] at hu
      rw [one_mul]
      exact abs_of_nonneg (integral_nonneg hu.1 (fun _ _ => norm_nonneg _))
    · refine ⟨-1,by simp,fun u hu => ?_⟩
      rw [uIcc_of_ge ha] at hu
      have hm : mass L a u ≤ 0 := by
        rw [mass,integral_symm]
        exact neg_nonpos.mpr (integral_nonneg hu.2 (fun _ _ => norm_nonneg _))
      rw [neg_one_mul,abs_of_nonpos hm]
  have hc : Continuous (fun u => s * (‖L u‖ * (|mass L a u|^n / n.factorial))) := by
    have := mass_cont a h
    fun_prop
  have e := integral_eq_sub_of_hasDerivAt (a := a) (b := t)
    (f := fun u => (s * mass L a u)^(n+1) / (n+1).factorial)
    (fun u hu => by rw [he u hu]; exact primitive a h n s u) (hc.intervalIntegrable a t)
  rw [intervalIntegral.integral_const_mul,← he t right_mem_uIcc,show mass L a a = 0 by simp [mass],
    mul_zero,zero_pow (Nat.succ_ne_zero _),zero_div,sub_zero] at e
  simpa only [abs_mul,hs,one_mul,abs_of_nonneg (by positivity :
    0 ≤ |mass L a t|^(n+1) / (n+1).factorial)] using congrArg abs e

variable [NormOneClass A]

omit [CompleteSpace A] in
theorem estimate (h : Continuous L) (n : ℕ) (t : ℝ) :
    ‖term L a n t‖ ≤ |mass L a t|^n / n.factorial := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    simp only [term]
    rw [← integrate_bound a h]
    have hb (u : ℝ) : ‖L u * term L a n u‖ ≤ ‖L u‖ * (|mass L a u|^n / n.factorial) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih u) (norm_nonneg _))
    have hc : Continuous (fun u => ‖L u‖ * (|mass L a u|^n / n.factorial)) := by
      have := mass_cont a h
      fun_prop
    rcases le_total a t with ht|ht
    · exact (norm_integral_le_of_norm_le ht (Eventually.of_forall fun u _ => hb u)
        (hc.intervalIntegrable _ _)).trans (le_abs_self _)
    · rw [integral_symm (f := fun u => L u * term L a n u),integral_symm (f := fun u => ‖L u‖ * _),norm_neg,abs_neg]
      exact (norm_integral_le_of_norm_le ht (Eventually.of_forall fun u _ => hb u)
        (hc.intervalIntegrable _ _)).trans (le_abs_self _)


def U (L : ℝ → A) (a t : ℝ) := ∑' n, term L a n t

theorem series (h : Continuous L) (t : ℝ) : Summable (fun n => term L a n t) :=
  (Real.summable_pow_div_factorial _).of_norm_bounded (fun n => estimate a h n t)

theorem initial (h : Continuous L) : U L a a = 1 := by
  rw [U,(series a h a).tsum_eq_zero_add]
  simp [term]

/-- The remainder is bounded by the corresponding tail of exp, starting
at the first omitted index. -/
theorem tail (h : Continuous L) (t : ℝ) (k : ℕ) :
    ‖U L a t - ∑ n ∈ Finset.range k, term L a n t‖ ≤
      ∑' n : ℕ, |mass L a t|^(n+k) / (n+k).factorial := by
  have hs := series a h t
  rw [U,← hs.sum_add_tsum_nat_add k,add_sub_cancel_left]
  have hn : Summable fun n => ‖term L a n t‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => estimate a h n t)
      (Real.summable_pow_div_factorial _)
  have h₁ := (summable_nat_add_iff k).mpr hn
  have h₂ := (summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial |mass L a t|)
  exact (norm_tsum_le_tsum_norm h₁).trans (h₁.tsum_le_tsum (fun n => estimate a h (n+k) t) h₂)


/-- Local uniform estimates for the derivative series justify
termwise differentiation on the full real line. -/
theorem rate (h : Continuous L) (t : ℝ) : HasDerivAt (U L a) (L t * U L a t) t := by
  let I := Ioo (t-1) (t+1)
  have ht : t ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := t-1) (b := t+1)).exists_bound_of_continuousOn h.continuousOn
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := t-1) (b := t+1)).exists_bound_of_continuousOn
    (mass_cont a h).continuousOn
  have hd (n : ℕ) (x : ℝ) (hx : x ∈ I) :
      ‖L x * term L a n x‖ ≤ C * (B^n / n.factorial) := by
    have hx' := Ioo_subset_Icc_self hx
    apply (norm_mul_le _ _).trans
    refine mul_le_mul (hc x hx') ((estimate a h n x).trans ?_) (norm_nonneg _) ?_
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x hx') n) (by positivity)
    · exact (norm_nonneg _).trans (hc x hx')
  have he := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => term L a (n+1)) (g' := fun n x => L x * term L a n x)
    ((Real.summable_pow_div_factorial B).mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => term_rate a h n x) hd ht ((summable_nat_add_iff 1).mpr (series a h t)) ht
  rw [(series a h t).tsum_mul_left] at he
  apply (he.const_add 1).congr_of_eventuallyEq
  filter_upwards with x
  exact (series a h x).tsum_eq_zero_add


end
end Theory.Dyson
