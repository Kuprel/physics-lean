import FromAxioms.SpectralBoost

/-!
# Spin and statistics without a free mode decomposition

Consider a diagonal field component with n spinor indices along the
boost direction, and its two orderings. Only real spectral covariance is
used. The locality test is the vanishing boundary value of the graded
bracket at equal time and a nonzero spatial separation. The proof derives
both boundary values from positive spectral measures, so no assumption
about a nonvanishing spacelike correlator is needed.
-/
namespace FromAxioms.LocalSpin
open MeasureTheory Filter Topology Complex SpectralBoost SpinStatistics
noncomputable section

variable {n : ℕ} (S : Spectrum n)

def radius (t x : ℝ) : ℝ := Real.sqrt (t^2+x^2)
def angle (t x : ℝ) : ℂ := (t + I*x) / radius t x

/-- The positive-energy regularization at imaginary time −it. -/
def W (t x : ℝ) := ∫ p, Complex.exp (-(t:ℂ) * energy p - I*x*(p.1-p.2 : ℂ)) ∂S.μ

private theorem radius_pos {t x : ℝ} (h : 0 < t ∨ x ≠ 0) : 0 < radius t x := by
  unfold radius
  rcases h with h|h <;> positivity

private theorem reciprocal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (angle t x)⁻¹ = (t - I*x) / radius t x := by
  have hr := radius_pos (x := x) (Or.inl ht)
  have h : (radius t x : ℂ)^2 = (t:ℂ)^2 + (x:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ t^2+x^2 by positivity)
  apply inv_eq_of_mul_eq_one_right
  unfold angle
  rw [div_mul_div_comm,← sq,h]
  have hn : (t:ℂ)^2 + (x:ℂ)^2 ≠ 0 := h ▸ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [div_eq_iff hn,one_mul,← sq_sub_sq,mul_pow,I_sq]
  ring

theorem regularized {t : ℝ} (ht : 0 < t) (x : ℝ) :
    W S t x = angle t x ^ n * mass S (radius t x) := by
  have hr := radius_pos (x := x) (Or.inl ht)
  have ha : 0 < (angle t x).re := by
    simp [angle,div_re]
    positivity
  rw [← complex_boost S hr ha]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  rw [kernel,reciprocal ht,angle]
  simp only [energy,Complex.ofReal_add]
  apply congrArg Complex.exp
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

theorem nonvanishing {x : ℝ} (hx : 0 < x) : 0 < mass S x ↔ S.μ ≠ 0 := by
  have supp : Function.support (damp x) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [mass,integral_pos_iff_support_of_nonneg
    (show 0 ≤ damp x from fun _ => (Real.exp_pos _).le) (S.laplace x hx),
    supp,Measure.measure_univ_pos]

private theorem mass_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t => mass S (radius t x)) (𝓝[>] (0:ℝ)) (𝓝 (mass S |x|)) := by
  apply tendsto_integral_filter_of_dominated_convergence (μ := S.μ)
    (F := fun t => damp (radius t x)) (damp |x|)
  · exact Eventually.of_forall fun _ =>
      (show Continuous (damp _) by unfold damp energy; fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [S.cone] with p hp
    have he : 0 ≤ energy p := add_nonneg hp.1 hp.2
    have hr : |x| ≤ radius t x := by
      rw [radius,← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    unfold damp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) he
  · exact S.laplace _ (abs_pos.mpr hx)
  · refine ae_of_all _ fun p => ?_
    have hc : Continuous (fun t => damp (radius t x) p) := by unfold radius damp; fun_prop
    simpa [radius,Real.sqrt_sq_eq_abs] using hc.continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem boundary {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t => W S t x) (𝓝[>] 0) (𝓝 ((I*x / |x|)^n * mass S |x|)) := by
  have hc : ContinuousAt (fun t => angle t x) 0 := by
    have hr := radius_pos (t := 0) (Or.inr hx)
    unfold angle
    exact ContinuousAt.div (by fun_prop) (by unfold radius; fun_prop) (Complex.ofReal_ne_zero.mpr hr.ne')
  have hh := (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have he := (hh.pow n).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (mass_limit S hx))
  refine Tendsto.congr' ?_ (by simpa [angle,radius,Real.sqrt_sq_eq_abs] using he)
  filter_upwards [self_mem_nhdsWithin] with t ht using (regularized S ht x).symm

variable (T : Spectrum n)

def LocalAt (ε x : ℝ) :=
  Tendsto (fun t => W S t x - (ε:ℂ) * W T t (-x)) (𝓝[>] 0) (𝓝 0)

private theorem phases {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    LocalAt S T ε x ↔
    (mass S x : ℂ) * Complex.I ^ n + ((-ε * (-1)^n * mass T x : ℝ) : ℂ) * Complex.I ^ n = 0 := by
  have hl := (boundary S hx.ne').sub ((boundary T (neg_ne_zero.mpr hx.ne')).const_mul (ε:ℂ))
  rw [abs_neg,abs_of_pos hx,Complex.ofReal_neg,mul_neg,neg_div,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr hx.ne'),neg_eq_neg_one_mul I,mul_pow] at hl
  have he : (Complex.I ^ n * mass S x - ε * ((-1:ℂ)^n * Complex.I ^ n * mass T x)) =
      (mass S x : ℂ) * Complex.I ^ n + ((-ε * (-1)^n * mass T x : ℝ) : ℂ) * Complex.I ^ n := by
    push_cast
    ring
  rw [he] at hl
  exact ⟨fun h => tendsto_nhds_unique hl h,fun h => by rw [h] at hl; exact hl⟩

/-- Each nontrivial component fixes the spacelike sign and has a partner
with the same positive Euclidean two-point reading. -/
theorem statistics {x ε : ℝ} (hx : 0 < x) (hs : ε = 1 ∨ ε = -1)
    (hn : S.μ ≠ 0 ∨ T.μ ≠ 0) (hl : LocalAt S T ε x) :
    ε = (-1)^n ∧ mass S x = mass T x ∧ 0 < mass S x := by
  have hp (U : Spectrum n) : 0 ≤ mass U x :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  let k := fun U : Spectrum n => (Real.sqrt (mass U x) : ℂ)
  have hk (U : Spectrum n) : ‖k U‖^2 = mass U x := by
    simp [k,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hp U)]
  have hnz : k S ≠ 0 ∨ k T ≠ 0 := by
    simp only [k,ne_eq,Complex.ofReal_eq_zero]
    exact hn.imp (fun h => Real.sqrt_ne_zero'.mpr ((nonvanishing S hx).mpr h))
      (fun h => Real.sqrt_ne_zero'.mpr ((nonvanishing T hx).mpr h))
  have hsign : -ε = 1 ∨ -ε = -1 := by rcases hs with rfl|rfl <;> norm_num
  have h := causality_forces_statistics_and_antimatter (fun _ => Complex.I ^ n) (fun _ _ => rfl)
    ![0,x,0,0] (by simpa [interval] using sq_pos_of_pos hx)
    (pow_ne_zero n I_ne_zero) (k S) (k T) hnz ((-1)^n) (-ε)
    (neg_one_pow_eq_or ℝ n) hsign (by rw [hk,hk]; exact (phases S T hx ε).mp hl)
  have he : mass S x = mass T x := by rw [← hk,← hk T,h.2]
  refine ⟨?_,he,?_⟩
  · have hz := h.1
    rcases neg_one_pow_eq_or ℝ n with h₁|h₁ <;> rw [h₁] at hz ⊢ <;> linarith
  · exact hn.elim (nonvanishing S hx).mpr (fun h => he.symm ▸ (nonvanishing T hx).mpr h)

/-- With the wrong sign even a single locality test forces both spectral
measures to vanish, hence the two-point functions vanish everywhere. -/
theorem wrong_sign {x ε : ℝ} (hx : 0 < x) (hs : ε = 1 ∨ ε = -1)
    (hw : ε ≠ (-1)^n) (hl : LocalAt S T ε x) :
    S.μ = 0 ∧ T.μ = 0 ∧ ∀ t y, W S t y = 0 ∧ W T t y = 0 := by
  have hn : ¬(S.μ ≠ 0 ∨ T.μ ≠ 0) := fun h => hw (statistics S T hx hs h hl).1
  push Not at hn
  exact ⟨hn.1,hn.2,fun t y => by simp [W,hn.1,hn.2]⟩

end
end FromAxioms.LocalSpin
