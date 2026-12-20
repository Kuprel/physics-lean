import math.HusimiWeighted

/-!
# Bounded scalar tests on the full alternating oscillator

The form exists before imposing the center constraint. Its operator
norm is controlled by the supremum of the test times the rank.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open QuantumField CompletedFock MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open Real (pi)

structure Test (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B

variable {n : ℕ} {f g : ℂ → ℂ}

theorem Test.mul_integrable (hf : Test f) {h : ℂ → ℂ} (hh : Integrable h) :
    Integrable (fun z => f z * h z) := by
  obtain ⟨c,hc⟩ := hf.bound
  refine (hh.norm.const_mul c).mono' (hf.cont.aestronglyMeasurable.mul
    hh.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)

theorem Test.combine (hf : Test f) (hg : Test g) (a b : ℂ) :
    Test (fun z => a * f z + b * g z) := by
  obtain ⟨A,h⟩ := hf.bound
  obtain ⟨B,k⟩ := hg.bound
  refine ⟨(continuous_const.mul hf.cont).add (continuous_const.mul hg.cont),
    ‖a‖*A + ‖b‖*B,fun z => ?_⟩
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul]
  gcongr
  · exact h _
  exact k _

def form (f : ℂ → ℂ) (p q : Fock (Fin n)) :=
  (pi:ℂ)⁻¹ * ∫ z, f z * symbol p q z

theorem form_combine (hf : Test f) (hg : Test g) (a b : ℂ) (p q : Fock (Fin n)) :
    form (fun z => a * f z + b * g z) p q = a * form f p q + b * form g p q := by
  have u := hf.mul_integrable (symbol_integrable p q)
  have v := hg.mul_integrable (symbol_integrable p q)
  simp only [form,add_mul,mul_assoc]
  rw [integral_add (u.const_mul _) (v.const_mul _),integral_const_mul,integral_const_mul]
  ring

theorem add_left (p q r : Fock (Fin n)) (z : ℂ) :
    symbol (p+q) r z = symbol p r z + symbol q r z := by
  simp only [symbol,FockSlice.atPoint,map_add,inner_add_left,add_mul,Finset.sum_add_distrib]

theorem scalar_left (p q : Fock (Fin n)) (c z : ℂ) :
    symbol (c • p) q z = conj c * symbol p q z := by
  simp only [symbol,FockSlice.atPoint,map_smul,inner_smul_left,mul_assoc,Finset.mul_sum]

theorem form_add (hf : Test f) (p q r : Fock (Fin n)) :
    form f (p+q) r = form f p r + form f q r := by
  simp only [form,add_left,mul_add]
  rw [integral_add (hf.mul_integrable (symbol_integrable p r))
    (hf.mul_integrable (symbol_integrable q r)),mul_add]

theorem form_scalar (f : ℂ → ℂ) (p q : Fock (Fin n)) (c : ℂ) :
    form f (c • p) q = conj c * form f p q := by
  simp only [form,scalar_left,mul_left_comm (f _) (conj c),integral_const_mul]
  ring

theorem form_bound (p q : Fock (Fin n)) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    ‖form f p q‖ ≤ B * n * ‖embed p‖ * ‖embed q‖ := by
  have a := (norm_nonneg _).trans (hb 0)
  have u : cost 0 q = n * ‖embed q‖^2 := by simp [cost]
  have h (s : ℝ) (hs : 0 ≤ s) :
      2*s*‖form f p q‖ ≤ n*‖embed p‖^2 + (s*B)^2*(n*‖embed q‖^2) := by
    have t := weighted p q 0 hs (B := B) (w := f) (fun z => by simpa using hb z)
    rw [u] at t
    rw [form,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      ← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ Real.pi_pos]
    linarith
  rcases a.eq_or_lt with a|a
  · subst B
    have z : f = 0 := funext fun z => norm_le_zero_iff.mp (hb z)
    simp [form,z]
  by_cases d : p = 0
  · subst p; simp [form,symbol,FockSlice.atPoint]
  by_cases e : q = 0
  · subst q; simp [form,symbol,FockSlice.atPoint]
  have hp := norm_pos_iff.mpr ((injective.ne d).trans_eq (map_zero embed))
  have hq := norm_pos_iff.mpr ((injective.ne e).trans_eq (map_zero embed))
  have t := h (‖embed p‖ / (B*‖embed q‖)) (by positivity)
  rw [div_mul_eq_mul_div,mul_comm B ‖embed q‖,mul_div_mul_right _ _ a.ne',
    div_pow,mul_left_comm _ (n:ℝ) (‖embed q‖^2),div_mul_cancel₀ _ (by positivity)] at t
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at t
  apply le_of_mul_le_mul_left _ hp
  linarith

end
end Theory.Husimi
