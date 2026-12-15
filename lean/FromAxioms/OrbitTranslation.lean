import FromAxioms.OrbitCovariance

/-!
# Translations in the recovered wavefunction space

The localized norms identify the original probabilities with the
wavefunction momentum distribution. Their Fourier transforms determine
all translation matrix elements by complex polarization.
-/

namespace FromAxioms.OrbitTranslation
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity OrbitValue LittleFiber MomentumSpectrum
open MomentumProjection BorelFrames OrbitTransform OrbitUnitary SpinWave
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {k : Shell O.mass} (L : Section k)

theorem probabilities (x : H) : distribution (transform L x) = (data h).μ x := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change _ = ((data h).μ x).real s
  have m : MeasurableSet ((@Shell.momentum O.mass) ⁻¹' s) := continuous_momentum.measurable hs
  have eq : ∫ p in Shell.momentum ⁻¹' s, ‖transform L x p‖^2 ∂O.measure =
      (∫⁻ p in Shell.momentum ⁻¹' s, density (transform L x) p ∂O.measure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (((Lp.stronglyMeasurable (transform L x)).norm.measurable.pow_const (2:ℕ)).aestronglyMeasurable)
  rw [distribution,Measure.map_apply continuous_momentum.measurable hs,withDensity_apply _ m,
    ← eq,← sq_norm _ hs,← (transform L).norm_map (P (data h) hs x)]
  apply Complex.ofReal_inj.mp
  have norm (f : Waves L) : (↑(‖f‖^2):ℂ) = inner ℂ f f := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  rw [← integral_complex_ofReal,← integral_indicator m,norm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [OrbitCovariance.projection_law L hs x] with p hp
  rw [hp]
  by_cases a : p.momentum ∈ s <;>
    simp [Set.indicator,a,inner_self_eq_norm_sq_to_K]

section Phase
variable {m : ℝ} {μ : Measure (Shell m)} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem mem (a : Four) (f : Lp V 2 μ) : MemLp (fun p => phase a p • f p) 2 μ := by
  have c : Continuous (phase a : Shell m → ℂ) :=
    (SpectralCharacters.continuous_e (paired a)).comp continuous_momentum
  exact (Lp.memLp f).of_le (c.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun p => by rw [norm_smul,norm_phase,one_mul])

def multiply (a : Four) : Module.End ℂ (Lp V 2 μ) where
  toFun f := (mem a f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mem a (f + g)).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add ((mem a f).toLp _) ((mem a g).toLp _),
      (mem a f).coeFn_toLp,(mem a g).coeFn_toLp] with p u v r s t
    simp only [u,v,r,Pi.add_apply,s,t,smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mem a (c • f)).coeFn_toLp,Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mem a f).toLp _),(mem a f).coeFn_toLp] with p u v r s
    simp only [RingHom.id_apply,u,v,r,Pi.smul_apply,s,smul_comm (phase a p) c]

theorem scalar (a : Four) (f : Lp V 2 μ) :
    charFunDual (distribution f) (paired a) = inner ℂ f (multiply a f) := by
  have c : Continuous (fun x => Complex.exp (↑(paired a x) * Complex.I)) :=
    SpectralCharacters.continuous_e (paired a)
  rw [charFunDual_apply,distribution,integral_map continuous_momentum.measurable.aemeasurable
    c.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
    (MomentumSpectrum.borel f) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem a f).coeFn_toLp] with p hp
  change _ = inner ℂ (f p) (((mem a f).toLp _) p)
  rw [hp,inner_smul_right,inner_self_eq_norm_sq_to_K,density,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,mul_comm]
  rfl

end Phase

theorem translate_law (a : Four) (x : H) :
    ⇑(transform L (U (MomentumSpectrum.translate a) x)) =ᵐ[O.measure]
      fun p => phase a p • transform L x p := by
  let T := transform L
  let V := T.toLinearMap.comp
    ((U (MomentumSpectrum.translate a)).toLinearMap.comp T.symm.toLinearMap)
  have same : V = multiply a := by
    apply (ext_inner_map _ _).mp
    intro f
    obtain ⟨y,rfl⟩ := T.surjective f
    rw [← inner_conj_symm,← inner_conj_symm (multiply a _),← scalar]
    congr 1
    change inner ℂ (T y) (T (U _ (T.symm (T y)))) = charFunDual (distribution (transform L y)) _
    rw [T.symm_apply_apply,T.inner_map_map,probabilities,(data h).spectral]
    change _ = inner ℂ y (U (MomentumSpectrum.translate (displacement (paired a))) y)
    rw [unpair]
  have d : V (T x) = T (U (MomentumSpectrum.translate a) x) := by
    change T (U _ (T.symm (T x))) = _
    rw [T.symm_apply_apply]
  change ⇑(T _) =ᵐ[O.measure] _
  rw [← d,same]
  exact (mem a (T x)).coeFn_toLp

theorem induced (g : Lifted) (x : H) :
    ∀ᵐ p ∂O.measure, transform L (U g x) p = phase g.shift p •
      rep L (residual L p g.linear) (transform L x (g.linear⁻¹ • p)) := by
  have e : U g x = U (MomentumSpectrum.translate g.shift) (RegularPacket.R U g.linear x) := by
    nth_rw 1 [← Imprimitivity.factor g]
    rw [map_mul]
    rfl
  rw [e]
  filter_upwards [translate_law L g.shift (RegularPacket.R U g.linear x),
    OrbitCovariance.frame L g.linear x] with p a b
  rw [a,b]
end
end FromAxioms.OrbitTranslation
