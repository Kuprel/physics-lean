import FromAxioms.SpacelikeSmearing
import FromAxioms.InteractingStatistics

/-!
# The sign from the real Fourier representation

Boost each separation into its equal-time frame. The boost contributes
a positive real density. Its sign cannot cancel the phase under
spacelike reversal. All changes of order of integration take place
at strictly positive damping. The two limiting values are derived.
-/
namespace FromAxioms.SpacelikeBoundary
open MeasureTheory Filter Topology Complex SpectralBoost LorentzSpectrum
  LocalSpin SpacelikeSmearing InteractingStatistics
noncomputable section

def length (x : Mom) := Real.sqrt (x.1*x.2)
def factor (x : Mom) := x.1/length x

private theorem bounds {x : Mom} (h : box x) :
    1 ≤ length x ∧ 0 < factor x ∧ factor x ≤ 4 := by
  have hr : 1 ≤ length x := by
    have he : 1 ≤ x.1*x.2 := one_le_mul_of_one_le_of_one_le h.1.1 h.2.1
    simpa only [length,Real.sqrt_one] using Real.sqrt_le_sqrt he
  have hp := zero_lt_one.trans_le hr
  exact ⟨hr,div_pos (zero_lt_one.trans_le h.1.1) hp,
    (div_le_iff₀ hp).mpr (by linarith [h.1.2])⟩

variable {n : ℕ} (S : Spectrum n)

theorem reduce {x : Mom} (hx : box x) (s t : ℝ) :
    (∫ p, wave s t p x ∂S.μ) =
      (factor x ^ n : ℝ) • W S (t*length x) (s*length x) := by
  obtain ⟨hl,hf,_⟩ := bounds hx
  have hp := zero_lt_one.trans_le hl
  have ha : length x * factor x = x.1 := mul_div_cancel₀ _ hp.ne'
  have hb : length x * (factor x)⁻¹ = x.2 := by
    rw [factor,inv_div,← mul_div_assoc,div_eq_iff (zero_lt_one.trans_le hx.1.1).ne',
      ← sq,length,Real.sq_sqrt (mul_nonneg (zero_le_one.trans hx.1.1) (zero_le_one.trans hx.2.1)),
      mul_comm]
  let F := fun p : Mom => Complex.exp (-(↑(t*length x):ℂ) * energy p -
      I*↑(s*length x)*(p.1-p.2 : ℂ))
  have eq : (fun p => wave s t p x) = fun p => F (boost (factor x) p) := by
    funext p
    simp only [F,wave,energy,boost,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv]
    have ha' := congrArg Complex.ofReal ha
    have hb' := congrArg Complex.ofReal hb
    push_cast at ha' hb'
    rw [← ha',← hb']
    congr 1
    ring
  have hm : Continuous F := by unfold F energy; fun_prop
  have hg : Measurable (boost (factor x)) := by unfold boost; fun_prop
  rw [eq,← integral_map hg.aemeasurable hm.aestronglyMeasurable,S.cov _ hf,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rfl

def density (x : Mom) := factor x ^ n * mass S (length x)

private theorem phase {x : Mom} (hx : box x) {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun t => ∫ p, wave s t p x ∂S.μ) (𝓝[>] 0)
      (𝓝 ((I*s)^n * density S x)) := by
  have hl := zero_lt_one.trans_le (bounds hx).1
  have hd : |s * length x| = length x := by rw [abs_mul,hs,one_mul,abs_of_pos hl]
  have hu : Tendsto (fun t : ℝ => t*length x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (length x)
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hl
  have h := (boundary S (abs_pos.mp (hd.symm ▸ hl : 0 < |s * length x|))).comp hu
  rw [hd,Complex.ofReal_mul,← mul_assoc,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr hl.ne')] at h
  simp_rw [reduce S hx]
  simpa only [Function.comp_def,density,Complex.ofReal_mul,Complex.real_smul,
    mul_comm,mul_assoc,mul_left_comm] using h.const_smul (factor x ^ n)

variable (J : Test)

def weight := ∫ x, density S x ∂J.σ

theorem positive (hn : S.μ ≠ 0) : 0 < weight S J := by
  let := finite_spectrum S
  have hp : ∀ᵐ x ∂J.σ, 0 < density S x := by
    filter_upwards [J.inside] with x hx
    obtain ⟨hl,hf,_⟩ := bounds hx
    exact mul_pos (pow_pos hf _) ((nonvanishing S (zero_lt_one.trans_le hl)).mpr hn)
  have hm : Continuous (fun p : Mom × Mom => damp (length p.1) p.2) := by
    unfold damp energy length
    fun_prop
  have hi : Integrable (density S) J.σ := by
    apply (integrable_const ((4:ℝ)^n * mass S 1)).mono'
    · have hf : Measurable (fun x => factor x ^ n) := by unfold factor length; fun_prop
      exact hf.aestronglyMeasurable.mul
        (hm.aestronglyMeasurable (μ := J.σ.prod S.μ)).integral_prod_right'
    filter_upwards [J.inside,hp] with x hx hx'
    rw [Real.norm_of_nonneg hx'.le]
    obtain ⟨hl,hf,hu⟩ := bounds hx
    exact mul_le_mul (pow_le_pow_left₀ hf.le hu n) (SmearedSpin.antitone S one_pos hl)
      ((nonvanishing S (zero_lt_one.trans_le hl)).mpr hn).le (by positivity)
  rw [weight,integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi]
  apply (Measure.measure_univ_pos.mpr J.nonzero).trans_le
  apply measure_mono_ae
  filter_upwards [hp] with x hx using fun _ => hx.ne'

private theorem wave_bound {s t : ℝ} (hs : |s| = 1) (ht : 0 < t) {x : Mom} (hx : box x) :
    ‖∫ p, wave s t p x ∂S.μ‖ ≤ 4^n * mass S 1 := by
  obtain ⟨hl,hf,hu⟩ := bounds hx
  have hp := zero_lt_one.trans_le hl
  let u := t * length x
  let v := s * length x
  have h : 0 < u := mul_pos ht hp
  have hr : 1 ≤ radius u v := by
    rw [radius]
    have hv : v^2 = (length x)^2 := by
      rw [← sq_abs v]
      simp [v,abs_mul,hs]
    rw [hv]
    exact hl.trans ((Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg u))))
  have ha : ‖angle u v‖ = 1 := by
    have hh : ‖(u:ℂ) + I*v‖ = radius u v := by
      rw [radius,← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,normSq_apply]
      simp [sq]
    have hpos := zero_lt_one.trans_le hr
    rw [angle,norm_div,hh,Complex.norm_real,Real.norm_of_nonneg hpos.le,div_self hpos.ne']
  rw [reduce S hx,regularized S h v,norm_smul,norm_mul,norm_pow,norm_pow,ha,one_pow,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ mass S (radius u v) from
      integral_nonneg fun _ => (Real.exp_pos _).le),Real.norm_of_nonneg hf.le]
  exact mul_le_mul (pow_le_pow_left₀ hf.le hu n) (SmearedSpin.antitone S one_pos hr)
    (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)

/-- The true, undamped Fourier pairing, with either orientation. -/
theorem value (h : tempered S) {s : ℝ} (hs : |s| = 1) :
    reading J S s 0 = (I*s)^n * weight S J := by
  let := finite_spectrum S
  apply tendsto_nhds_unique (real_limit J S h hs)
  rw [weight,← integral_complex_ofReal,← integral_const_mul]
  have eq : (fun t => ∫ x, ∫ p, wave s t p x ∂S.μ ∂J.σ) =ᶠ[𝓝[>] 0] reading J S s := by
    filter_upwards [self_mem_nhdsWithin] with t ht using (interchange J S ht s).symm
  refine Tendsto.congr' eq (tendsto_integral_filter_of_dominated_convergence
    (fun _ => (4:ℝ)^n * mass S 1) ?_ ?_ (integrable_const _) ?_)
  · refine Eventually.of_forall fun t => ?_
    have hm : Continuous (fun p : Mom × Mom => wave s t p.2 p.1) := by
      unfold wave
      fun_prop
    exact (hm.aestronglyMeasurable (μ := J.σ.prod S.μ)).integral_prod_right'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [J.inside] with x hx using wave_bound S hs ht hx
  · filter_upwards [J.inside] with x hx using phase S hx hs

/-- A common exchange law in the two orientations is sufficient.
The opposite order may have a different spectral measure. -/
theorem exchange {a b : ℕ} (D T : Data a b) (hn : (projected D).μ ≠ 0)
    (z : ℂ)
    (h : reading J (projected D) 1 0 = z * reading J (projected T) (-1) 0)
    (k : reading J (projected T) (-1) 0 = z * reading J (projected D) 1 0) :
    z = (-1)^(a+b) := by
  have hp := positive _ J hn
  have h₁ := value _ J (tempered_projection D) (s := 1) (by simp)
  have h₂ := value _ J (tempered_projection T) (s := -1) (by simp)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,mul_one,mul_neg] at h₁ h₂
  rw [h₁,h₂] at h k
  let m := magnitude a b
  have hn' : Complex.I ^ m * weight (projected D) J ≠ (0:ℂ) :=
    mul_ne_zero (pow_ne_zero _ I_ne_zero) (ofReal_ne_zero.mpr hp.ne')
  have hs : z*z = 1 := (mul_eq_right₀ hn').mp (by rw [mul_assoc,← k,← h])
  have hu : ‖z‖ = 1 := by
    have he := congrArg norm hs
    rw [norm_mul,norm_one] at he
    nlinarith [norm_nonneg z]
  have ht : 0 ≤ weight (projected T) J := by
    apply integral_nonneg_of_ae
    filter_upwards [J.inside] with x hx
    exact mul_nonneg (pow_nonneg (bounds hx).2.1.le _)
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  have he := congrArg norm h
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,hu,one_mul,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg ht] at he
  rw [← he,neg_eq_neg_one_mul I,mul_pow,mul_assoc] at k
  exact ((mul_right_cancel₀ hn' k).symm).trans (LorentzSpectrum.parity a b)

end
end FromAxioms.SpacelikeBoundary
