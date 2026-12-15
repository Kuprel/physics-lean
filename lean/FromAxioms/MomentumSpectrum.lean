import FromAxioms.ParticleHilbert

/-!
# Momentum distributions from translations

The matrix coefficient of a spacetime translation in a square-integrable
state is the characteristic function of its finite momentum measure.
Uniqueness of characteristic functions recovers the measure on spacetime
and hence the squared norm almost everywhere on a fixed shell.
-/

namespace FromAxioms.MomentumSpectrum
open MeasureTheory Filter Wigner SpinFrame SpinPoincare SpinWave BorelFrames Matrix
open scoped ENNReal
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

abbrev Rep (μ : Measure (Shell m)) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Lifted →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ)

def translate (a : Four) : Lifted := ⟨a,1⟩

def TranslationLaw (U : Rep μ V) : Prop :=
  ∀ a f, ⇑(U (translate a) f) =ᵐ[μ] fun p => phase a p • f p

def density (f : Lp V 2 μ) (p : Shell m) : ℝ≥0∞ := ENNReal.ofReal (‖f p‖ ^ 2)

omit [NormedSpace ℂ V] in
theorem borel (f : Lp V 2 μ) : Measurable (density f) :=
  ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable f).norm.measurable).pow_const 2)

omit [NormedSpace ℂ V] in
theorem finite (f : Lp V 2 μ) : ∫⁻ p, density f p ∂μ ≠ ∞ := by
  have h : MemLp (⇑f) (↑(2:ℕ)) μ := by simpa using Lp.memLp f
  have i := h.integrable_norm_pow (by norm_num)
  exact (lintegral_ofReal_ne_top_iff_integrable i.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr i

def distribution (f : Lp V 2 μ) : Measure Four :=
  (μ.withDensity (density f)).map Shell.momentum

instance (f : Lp V 2 μ) : IsFiniteMeasure (distribution f) := by
  let : IsFiniteMeasure (μ.withDensity (density f)) := isFiniteMeasure_withDensity (finite f)
  unfold distribution
  infer_instance

/-- The metric is invertible, so translations test the whole real dual. -/
def displacement (L : StrongDual ℝ Four) : Four :=
  Gauge.metric *ᵥ fun i => L (Pi.single i 1)

theorem character (L : StrongDual ℝ Four) (p : Shell m) :
    phase (displacement L) p = Complex.exp (↑(L p.momentum) * Complex.I) := by
  have e : ∑ i, p.momentum i • (Pi.single i 1 : Four) = p.momentum := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have d := congrArg L e
  simp only [map_sum,map_smul,smul_eq_mul] at d
  rw [phase,displacement,Matrix.mulVec_mulVec,metric_mul_metric,one_mulVec,dotProduct,d]

section Inner
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem characteristic {U : Rep μ V} (h : TranslationLaw U)
    (f : Lp V 2 μ) (L : StrongDual ℝ Four) :
    charFunDual (distribution f) L =
      inner ℂ f (U (translate (displacement L)) f) := by
  have c : Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  rw [charFunDual_apply,distribution,integral_map continuous_momentum.measurable.aemeasurable
    c.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul (borel f)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h (displacement L) f] with p hp
  rw [hp,inner_smul_right,character,inner_self_eq_norm_sq_to_K,density,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,mul_comm]
  rfl

theorem same_distribution {l : ℝ} {ν : Measure (Shell l)} {U : Rep μ V} {R : Rep ν W}
    (hu : TranslationLaw U) (hr : TranslationLaw R) (f : Lp V 2 μ) (g : Lp W 2 ν)
    (h : ∀ a, inner ℂ f (U (translate a) f) = inner ℂ g (R (translate a) g)) :
    distribution f = distribution g := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [characteristic hu,characteristic hr,h]

omit [InnerProductSpace ℂ V] [InnerProductSpace ℂ W] in
theorem norm_ae {f : Lp V 2 μ} {g : Lp W 2 μ} (h : distribution f = distribution g) :
    ∀ᵐ p ∂μ, ‖f p‖ = ‖g p‖ := by
  have d : μ.withDensity (density f) = μ.withDensity (density g) := by
    ext s hs
    obtain ⟨t,ht,rfl⟩ := hs
    have e := congrArg (fun ν : Measure Four => ν t) h
    simpa only [distribution,Measure.map_apply continuous_momentum.measurable ht] using e
  filter_upwards [(withDensity_eq_iff (borel f).aemeasurable (borel g).aemeasurable
    (finite f)).mp d] with p e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp e)

/-- Orthogonality under all translations implies pointwise orthogonality
almost everywhere. This uses polarization, without a point evaluation on L². -/
theorem orthogonal {U : Rep μ V} (hu : TranslationLaw U) (f g : Lp V 2 μ)
    (a : ∀ t, inner ℂ f (U (translate t) g) = 0)
    (b : ∀ t, inner ℂ g (U (translate t) f) = 0) :
    ∀ᵐ p ∂μ, inner ℂ (f p) (g p) = 0 := by
  have aux (c : ℂ) : ∀ᵐ p ∂μ, ‖f p + c • g p‖ = ‖f p - c • g p‖ := by
    have e := same_distribution hu hu (f + c • g) (f - c • g) (by
      intro t
      simp only [map_add,map_smul,map_sub,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,a,b]
      ring)
    filter_upwards [norm_ae e,Lp.coeFn_add f (c • g),Lp.coeFn_sub f (c • g),
      Lp.coeFn_smul c g] with p h add sub smul
    simpa only [add,sub,Pi.add_apply,Pi.sub_apply,smul,Pi.smul_apply] using h
  filter_upwards [aux 1,aux (RCLike.I : ℂ)] with p x y
  rw [one_smul] at x
  rw [inner_eq_sum_norm_sq_div_four,x,y]
  ring

end Inner

omit [NormedSpace ℂ V] [NormedSpace ℂ W] in
theorem mass_unique {l : ℝ} {ν : Measure (Shell l)} {f : Lp V 2 μ} {g : Lp W 2 ν}
    (hm : 0 ≤ m) (hl : 0 ≤ l) (nz : f ≠ 0) (eq : distribution f = distribution g) : m = l := by
  by_contra ne
  let S := {p : Four | Wigner.interval p = -m^2}
  have hs : MeasurableSet S := by
    apply IsClosed.measurableSet
    apply isClosed_eq _ continuous_const
    unfold Wigner.interval
    fun_prop
  have i : (@Shell.momentum m) ⁻¹' S = Set.univ :=
    Set.eq_univ_of_forall fun p => p.on_shell
  have j : (@Shell.momentum l) ⁻¹' S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p e
    have v : -l^2 = -m^2 := p.on_shell.symm.trans e
    exact ne ((sq_eq_sq₀ hm hl).mp (neg_injective v.symm))
  have t := congrArg (fun ρ : Measure Four => ρ S) eq
  simp only [distribution,Measure.map_apply continuous_momentum.measurable hs,i,j,
    measure_empty] at t
  have z := (withDensity_eq_zero_iff (borel f).aemeasurable).mp (Measure.measure_univ_eq_zero.mp t)
  apply nz
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero V 2 μ).symm
  filter_upwards [z] with p hp
  have a : ‖f p‖^2 = (0:ℝ) := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) le_rfl).mp
    (hp.trans ENNReal.ofReal_zero.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp a)

theorem massive_law (hm : 0 < m) (n : ℕ) : TranslationLaw (μ := ShellMeasure.massive hm) (V := SpinPower.space n) (ParticleHilbert.massive hm n) := by
  intro a f
  refine (ParticleHilbert.massive_ae hm n (translate a) f).trans ?_
  exact Eventually.of_forall fun p => SpinWave.translation (rest hm) (SpinOrbit.massive hm) (SpinPower.spin hm n) a f p

theorem light_law (n : ℤ) : TranslationLaw (ParticleHilbert.light n) := by
  intro a f
  refine (ParticleHilbert.light_ae _ _ _).trans ?_
  exact Eventually.of_forall fun p => SpinWave.translation lightRay SpinOrbit.massless (helicity n) a f p
end
end FromAxioms.MomentumSpectrum
