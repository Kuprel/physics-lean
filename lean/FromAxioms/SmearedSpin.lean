import FromAxioms.LocalSpin

/-!
# An exchange test on distributed spacelike separations

Use a finite positive test measure supported at distances bounded away
from zero. The exchange phase may initially be any unit complex number.
The hypothesis is the vanishing of the averaged bracket in the boundary
limit. Pointwise locality, free fields and isolated mass shells are not
assumed.
-/
namespace FromAxioms.SmearedSpin
open MeasureTheory Filter Topology Complex SpectralBoost LocalSpin
noncomputable section

variable {n : ℕ} (S : Spectrum n) {a : ℝ}
    (σ : Measure ℝ) [IsFiniteMeasure σ] (ha : 0 < a) (hs : ∀ᵐ x ∂σ, a ≤ x)

theorem antitone {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) : mass S v ≤ mass S u := by
  apply integral_mono_ae (S.laplace _ (hu.trans_le hv)) (S.laplace _ hu)
  filter_upwards [S.cone] with p hp
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) (add_nonneg hp.1 hp.2))

def average := ∫ x, mass S x ∂σ

include ha hs

private theorem mass_int : Integrable (mass S) σ := by
  have hm : Antitone (fun x => mass S (max a x)) :=
    fun _ _ h => antitone S (ha.trans_le (le_max_left ..)) (max_le_max_left _ h)
  have hm' : AEStronglyMeasurable (mass S) σ := by
    apply hm.measurable.aestronglyMeasurable.congr
    filter_upwards [hs] with x hx using congrArg (mass S) (max_eq_right hx)
  apply (integrable_const (mass S a)).mono' hm'
  filter_upwards [hs] with x hx
  have hp : 0 ≤ mass S x := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hp]
  exact antitone S ha hx

theorem positive (hσ : σ ≠ 0) (hn : S.μ ≠ 0) : 0 < average S σ := by
  have hp : ∀ᵐ x ∂σ, 0 < mass S x := by
    filter_upwards [hs] with x hx using (nonvanishing S (ha.trans_le hx)).mpr hn
  rw [average,integral_pos_iff_support_of_nonneg_ae
    (show 0 ≤ᵐ[σ] mass S from hp.mono fun _ h => h.le) (mass_int S σ ha hs)]
  apply (Measure.measure_univ_pos.mpr hσ).trans_le
  apply measure_mono_ae
  filter_upwards [hp] with x hx using fun _ => hx.ne'

omit ha hs in
private theorem unit_angle {t : ℝ} (ht : 0 < t) (x : ℝ) : ‖angle t x‖ = 1 := by
  have hp : 0 < radius t x := by unfold radius; positivity
  have hn : ‖(t:ℂ) + I*x‖ = radius t x := by
    rw [radius,← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,normSq_apply]
    simp [sq]
  rw [angle,norm_div,hn,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']

private theorem limit (s : ℝ) (h : |s| = 1) :
    Tendsto (fun t => ∫ x, W S t (s*x) ∂σ) (𝓝[>] 0)
      (𝓝 ((I*s)^n * average S σ)) := by
  have hx (x : ℝ) (hax : a ≤ x) : |s*x| = x := by
    rw [abs_mul,h,one_mul,abs_of_pos (ha.trans_le hax)]
  have hr (t x : ℝ) (hax : a ≤ x) : a ≤ radius t (s*x) := by
    refine hax.trans ?_
    calc
      x = Real.sqrt ((s*x)^2) := by rw [Real.sqrt_sq_eq_abs,hx x hax]
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))
  have hm : Antitone (fun x => mass S (max a x)) :=
    fun _ _ h => antitone S (ha.trans_le (le_max_left ..)) (max_le_max_left _ h)
  rw [average,← integral_complex_ofReal,← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => mass S a)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hc : Measurable (fun x => (angle t (s*x))^n *
        (mass S (max a (radius t (s*x))) : ℂ)) := by
      refine Measurable.mul ?_ (Complex.measurable_ofReal.comp
        (hm.measurable.comp (show Measurable (fun x => radius t (s*x)) by unfold radius; fun_prop)))
      unfold angle radius
      fun_prop
    apply hc.aestronglyMeasurable.congr
    filter_upwards [hs] with x hax
    rw [regularized S ht',max_eq_right (hr t x hax)]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hs] with x hax
    have ht' : 0 < t := ht
    have hp : 0 ≤ mass S (radius t (s*x)) := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [regularized S ht',norm_mul,norm_pow,unit_angle ht',one_pow,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hp]
    exact antitone S ha (hr t x hax)
  · filter_upwards [hs] with x hax
    have hp := ha.trans_le hax
    have he := boundary S (abs_pos.mp (show 0 < |s*x| by rwa [hx x hax]))
    rw [hx x hax,Complex.ofReal_mul,← mul_assoc,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')] at he
    exact he

variable (T : Spectrum n)

def WeakLocal (z : ℂ) :=
  Tendsto (fun t => (∫ x, W S t x ∂σ) - z * (∫ x, W T t (-x) ∂σ)) (𝓝[>] 0) (𝓝 0)

theorem criterion (z : ℂ) : WeakLocal S σ T z ↔
    (average S σ : ℂ) = z * ((-1:ℂ)^n * average T σ) := by
  have h₁ := limit S σ ha hs 1 (by simp)
  have h₂ := limit T σ ha hs (-1) (by simp)
  simp only [one_mul,neg_one_mul,Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg] at h₁ h₂
  have h := h₁.sub (h₂.const_mul z)
  have he : Complex.I ^ n * average S σ - z * ((-Complex.I)^n * average T σ) =
      Complex.I ^ n * ((average S σ : ℂ) - z * ((-1:ℂ)^n * average T σ)) := by
    rw [neg_eq_neg_one_mul Complex.I,mul_pow]
    ring
  rw [he] at h
  constructor
  · intro hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique h hl)).resolve_left
      (pow_ne_zero _ Complex.I_ne_zero))
  · intro heq
    rw [heq,sub_self,mul_zero] at h
    exact h

theorem statistics {z : ℂ} (hu : ‖z‖ = 1) (hσ : σ ≠ 0)
    (hn : S.μ ≠ 0 ∨ T.μ ≠ 0) (hl : WeakLocal S σ T z) :
    z = (-1)^n ∧ average S σ = average T σ ∧ 0 < average T σ := by
  have he := (criterion S σ ha hs T z).mp hl
  have hp (U : Spectrum n) : 0 ≤ average U σ :=
    integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le
  have hs' := congrArg norm he
  simp only [norm_mul,hu,one_mul,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_real,
    Real.norm_of_nonneg (hp _)] at hs'
  have ht : 0 < average T σ := hn.elim (fun h => hs' ▸ positive S σ ha hs hσ h)
    (positive T σ ha hs hσ)
  rw [hs',← mul_assoc] at he
  have hz := (mul_eq_right₀ (Complex.ofReal_ne_zero.mpr ht.ne')).mp he.symm
  have hsq : ((-1:ℂ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  refine ⟨?_,hs',ht⟩
  calc
    z = z * ((-1:ℂ)^n)^2 := by rw [hsq,mul_one]
    _ = _ := by rw [sq,← mul_assoc,hz,one_mul]

/-- For an arbitrary interacting operator algebra it suffices that a
vacuum test sees the exchange relation of two spacelike operators. -/
theorem exchange {A : Type*} [Ring A] [Algebra ℂ A] (X Y : A)
    {z : ℂ} (hu : ‖z‖ = 1) (hσ : σ ≠ 0) (hn : S.μ ≠ 0 ∨ T.μ ≠ 0)
    (vac : A →ₗ[ℂ] ℂ)
    (forward : Tendsto (fun t => ∫ x, W S t x ∂σ) (𝓝[>] 0) (𝓝 (vac (X*Y))))
    (reverse : Tendsto (fun t => ∫ x, W T t (-x) ∂σ) (𝓝[>] 0) (𝓝 (vac (Y*X))))
    (locality : X*Y = z • (Y*X)) :
    z = (-1)^n ∧ X*Y = ((-1:ℂ)^n) • (Y*X) := by
  have hl := forward.sub (reverse.const_mul z)
  rw [locality,map_smul,smul_eq_mul,sub_self] at hl
  have hz := (statistics S σ ha hs T hu hσ hn hl).1
  exact ⟨hz,by rw [← hz,locality]⟩

open SpinStatistics Matrix

/-- Orientation cannot supply a different factor on the reversed pair.
Consequently the phase norm follows from frame invariance and the two
exchange relations, even when no restriction is imposed on the factor. -/
theorem covariant_exchange {A : Type*} [Ring A] [Algebra ℂ A] (X Y : A)
    (hσ : σ ≠ 0) (hn : S.μ ≠ 0) (vac : A →ₗ[ℂ] ℂ)
    (forward : Tendsto (fun t => ∫ x, W S t x ∂σ) (𝓝[>] 0) (𝓝 (vac (X*Y))))
    (reverse : Tendsto (fun t => ∫ x, W T t (-x) ∂σ) (𝓝[>] 0) (𝓝 (vac (Y*X))))
    (z : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) (hx : 0 < interval x)
    (frame : ∀ Λ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ → z (Λ *ᵥ x) = z x)
    (xy : X*Y = z x • (Y*X)) (yx : Y*X = z (-x) • (X*Y)) :
    z x = (-1)^n ∧ X*Y = ((-1:ℂ)^n) • (Y*X) := by
  obtain ⟨Λ,hl,hp,ht,hr⟩ := spacelike_can_be_reversed x hx
  rw [← hr,frame Λ hl hp ht] at yx
  have hv := limit S σ ha hs 1 (by simp)
  simp only [one_mul,Complex.ofReal_one,mul_one] at hv
  have hnz : vac (X*Y) ≠ 0 := by
    rw [tendsto_nhds_unique forward hv]
    exact mul_ne_zero (pow_ne_zero _ I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (positive S σ ha hs hσ hn).ne')
  have eq := congrArg vac xy
  rw [yx,smul_smul,map_smul,smul_eq_mul] at eq
  have he := (mul_eq_right₀ hnz).mp eq.symm
  have hu : ‖z x‖ = 1 := by
    have hh := congrArg norm he
    rw [norm_mul,norm_one] at hh
    nlinarith [norm_nonneg (z x)]
  exact exchange S σ ha hs T X Y hu hσ (Or.inl hn) vac forward reverse xy

end
end FromAxioms.SmearedSpin
