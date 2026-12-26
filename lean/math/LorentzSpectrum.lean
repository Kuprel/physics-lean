import math.SmearedSpin

/-!
# The two-point spectrum of an arbitrary spin component

Use light-cone coordinates (E−p₁)/2, (E+p₁)/2 and both transverse
momenta. A component has a upper and b lower boost weights, with
arbitrary nonnegative a,b. The real covariance factor of its two-point
measure is x^a/x^b. Project the positive tempered measure, reversing
the longitudinal axis if necessary. The resulting exponent has the
parity of the total number of spinor indices.
-/
namespace Theory.LorentzSpectrum
open MeasureTheory SpectralBoost
noncomputable section

abbrev Four := Mom × (ℝ × ℝ)

def change (x : ℝ) (p : Four) : Four := (boost x p.1,p.2)
def forward (p : Four) :=
  0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2.1^2 + p.2.2^2 ≤ 4*p.1.1*p.1.2

structure Data (a b : ℕ) where
  μ : Measure Four
  support : ∀ᵐ p ∂μ, forward p
  growth : ∃ d : ℕ, Integrable (fun p => ((1 + energy p.1)^d)⁻¹) μ
  real_boost : ∀ x : ℝ, 0 < x →
    Measure.map (change x) μ = ENNReal.ofReal (x^a/x^b) • μ

def magnitude (a b : ℕ) := if b ≤ a then a-b else b-a
def axis (a b : ℕ) (p : Four) : Mom := if b ≤ a then p.1 else p.1.swap

theorem parity (a b : ℕ) : (-1:ℂ)^magnitude a b = (-1:ℂ)^(a+b) := by
  by_cases h : b ≤ a
  · rw [magnitude,ite_eq_left h,show a+b = a-b+2*b by omega,pow_add,pow_mul,
      neg_one_sq,one_pow,mul_one]
  · rw [magnitude,ite_eq_right h,show a+b = b-a+2*a by omega,pow_add,pow_mul,
      neg_one_sq,one_pow,mul_one]

private theorem bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (d : ℕ) :
    Real.exp (-r*x) ≤ (Real.exp r * d.factorial / r^d) * ((1+x)^d)⁻¹ := by
  have ht := Real.pow_div_factorial_le_exp (r*(1+x)) (by positivity) d
  rw [mul_pow, mul_add, mul_one,Real.exp_add] at ht
  rw [neg_mul,Real.exp_neg]
  have hn : 0 < (d.factorial : ℝ) := by positivity
  field_simp at ht ⊢
  nlinarith only [ht]

variable {a b : ℕ} (S : Data a b)

theorem measurable_axis (a b : ℕ) : Measurable (axis a b) := by
  unfold axis
  split_ifs <;> fun_prop

theorem laplace (r : ℝ) (hr : 0 < r) :
    Integrable (damp r) (Measure.map (axis a b) S.μ) := by
  have h : Continuous (damp r) := by unfold damp energy; fun_prop
  rw [integrable_map_measure h.aestronglyMeasurable (measurable_axis a b).aemeasurable]
  obtain ⟨d,hd⟩ := S.growth
  apply (hd.const_mul (Real.exp r * d.factorial / r^d)).mono'
    (h.measurable.comp (measurable_axis a b)).aestronglyMeasurable
  filter_upwards [S.support] with p hp
  have hm : energy (axis a b p) = energy p.1 := by
    unfold energy axis
    split_ifs <;> simp [add_comm]
  simp only [Function.comp_apply,damp,hm,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact bound (add_nonneg hp.1 hp.2.1) hr d

theorem covariance {x : ℝ} (hx : 0 < x) :
    Measure.map (boost x) (Measure.map (axis a b) S.μ) =
      ENNReal.ofReal (x^magnitude a b) • Measure.map (axis a b) S.μ := by
  have hb (y : ℝ) : Measurable (boost y) := by unfold boost; fun_prop
  have hc (y : ℝ) : Measurable (change y) := (hb y |>.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map (hb x) (measurable_axis a b)]
  by_cases he : b ≤ a
  · have hh : boost x ∘ axis a b = axis a b ∘ change x := by
      funext p
      simp [axis,he,change]
    rw [hh,← Measure.map_map (measurable_axis a b) (hc x),S.real_boost _ hx,
      Measure.map_smul _ (measurable_axis a b).aemeasurable,
      magnitude,ite_eq_left he,pow_sub₀ x hx.ne' he,div_eq_mul_inv]
  · have hh : boost x ∘ axis a b = axis a b ∘ change x⁻¹ := by
      funext p
      simp [axis,he,change,boost]
    rw [hh,← Measure.map_map (measurable_axis a b) (hc _),S.real_boost _ (inv_pos.mpr hx),
      Measure.map_smul _ (measurable_axis a b).aemeasurable,magnitude,ite_eq_right he,pow_sub₀ x hx.ne' (by omega : a ≤ b),
      inv_pow,inv_pow,inv_div_inv,div_eq_mul_inv]

def projected : Spectrum (magnitude a b) where
  μ := Measure.map (axis a b) S.μ
  cone := by
    rw [ae_map_iff (measurable_axis a b).aemeasurable (by measurability)]
    filter_upwards [S.support] with p hp
    unfold axis
    split_ifs
    · exact ⟨hp.1,hp.2.1⟩
    · exact ⟨hp.2.1,hp.1⟩
  laplace := laplace S
  cov := fun _ => covariance S

theorem nonzero : (projected S).μ ≠ 0 ↔ S.μ ≠ 0 :=
  not_congr (Measure.map_eq_zero_iff (measurable_axis a b).aemeasurable)

end
end Theory.LorentzSpectrum
