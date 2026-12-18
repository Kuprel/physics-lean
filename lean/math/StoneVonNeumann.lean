import math.WeylSchrodinger
import math.SchrodingerLimits

/-!
# Stone–von Neumann theorem on Euclidean configuration space

Every nonzero wavefunction is cyclic for translations and modulations.
The proof pairs the ordinary Fourier transform with Schwartz tests so that
no pointwise inversion hypothesis on an arbitrary L¹ function is needed.
-/
namespace Theory.Weyl.Model
open MeasureTheory Complex Filter WithLp FourierTransform Real SchwartzMap
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Injectivity of the integral Fourier transform on L¹. -/
theorem fourier_injective_zero {f : X → ℂ} (hf : Integrable f)
    (h : ∀ ξ, 𝓕 f ξ = 0) : ∀ᵐ x, f x = 0 := by
  have test (g : 𝓢(X,ℂ)) : (∫ x, 𝓕 g x • f x) = 0 := by
    have e : (∫ x, 𝓕 g x • f x) = ∫ x, g x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ X)
        continuous_fourierChar continuous_inner g.integrable hf
    rw [e]
    simp [h]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hc
  have hh : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using test (𝓕⁻ (hh.toSchwartzMap hd))

theorem modulation (p : X) (u : Space X) :
    ⇑((system X).W (point 0 p) u) =ᵐ[volume] fun x => cexp (↑(2*π*⟪p,x⟫_ℝ) * I) * u x := by
  simpa [point,factor] using system_formula (point 0 p) u

theorem translation (q : X) (u : Space X) : (system X).W (point q 0) u = translate q u := by
  apply Lp.ext
  filter_upwards [system_formula (point q 0) u,translate_ae q u] with x h k
  rw [h,k]
  simp [factor,point]

theorem modulated_inner (u v : Space X) (p : X) :
    ⟪(system X).W (point 0 p) u,v⟫_ℂ = 𝓕 (fun x => ⟪u x,v x⟫_ℂ) p := by
  rw [L2.inner_def,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [modulation p u] with x h
  rw [h,← smul_eq_mul,inner_smul_left,← exp_conj, map_mul,conj_I,conj_ofReal,
    real_inner_comm x p]
  simp [neg_mul]

theorem total {u : Space X} (hu : u ≠ 0) : CyclicIsometry.Total (fun a => (system X).W a u) := by
  intro v hv
  have all (q : X) : ∀ᵐ x, ⟪u (x-q),v x⟫_ℂ = 0 := by
    have e (p : X) : 𝓕 (fun x => ⟪translate q u x,v x⟫_ℂ) p = 0 := by
      rw [← modulated_inner,← translation,(system X).mul,inner_smul_left,hv,mul_zero]
    filter_upwards [fourier_injective_zero (L2.integrable_inner _ _) e,
      translate_ae q u] with x h k
    rwa [k] at h
  have flip : ∀ᵐ x, ∀ᵐ q, ⟪u (x-q),v x⟫_ℂ = 0 := by
    refine (Measure.ae_ae_comm (p := fun q x => ⟪u (x-q),v x⟫_ℂ = 0) ?_).mp
      (Eventually.of_forall all)
    have hu' := (Lp.stronglyMeasurable u).measurable
    have hv' := (Lp.stronglyMeasurable v).measurable
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [flip] with x h
  change v x = 0
  by_contra ne
  apply hu
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae h] with y hy
  simpa [RCLike.inner_apply',ne] using hy

theorem irreducible : (system X).Irreducible := by
  intro L closed stable
  by_cases e : L = ⊥
  · exact Or.inl e
  obtain ⟨u,hu,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  exact Or.inr (CyclicIsometry.full (total n) closed (fun a => stable a u hu))

theorem translate_continuous (u : Space X) : Continuous (fun q => translate q u) := by
  let g (q : X) : C(X,X) := ⟨fun x => x-q,by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  exact continuous_const.compMeasurePreservingLp (f := fun _ : X => u) hg
    (fun q => measurePreserving_sub_right volume q) ENNReal.ofNat_ne_top

theorem modulate_continuous (u : Space X) :
    Continuous (fun p => (system X).W (point 0 p) u) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply SchrodingerMath.l2_limit (fun s => modulation s u)
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [modulation p u] with x hx
    rw [hx,norm_mul,norm_mul,norm_exp_ofReal_mul_I,norm_exp_ofReal_mul_I]
  · filter_upwards [modulation p u] with x hx
    rw [hx]
    exact (show Continuous (fun s => cexp (↑(2*π*⟪s,x⟫_ℝ)*I) * u x) by fun_prop).tendsto p

theorem regular : (system X).Regular := by
  intro u
  let M (z : Points X) := (system X).W (point 0 z.snd)
  let T (z : Points X) := translate z.fst u
  have hc : Continuous (fun z => M z (T z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have h : Continuous (fun w : Points X => M w (T z)) :=
      (modulate_continuous (T z)).comp (by fun_prop : Continuous (fun w : Points X => w.snd))
    apply (h.tendsto z).congr_dist
    simp only [LinearIsometryEquiv.dist_map,dist_comm (T z)]
    exact tendsto_iff_dist_tendsto_zero.mp
      (((translate_continuous u).comp (by fun_prop : Continuous
        (fun w : Points X => w.fst))).tendsto z)
  have he : (fun z => (system X).W z u) =
      fun z => (phase (canonical X) (point 0 z.snd) (point z.fst 0))⁻¹ • M z (T z) := by
    funext z
    unfold M T
    rw [← translation,(system X).mul,phase,inv_smul_smul₀ (Complex.exp_ne_zero _)]
    congr 2
    apply ofLp_injective 2
    simp [point]
    rfl
  rw [he]
  have hm : Continuous (fun z : Points X =>
      (phase (canonical X) (point 0 z.snd) (point z.fst 0))⁻¹) := by
    apply Continuous.inv₀ _ (fun _ => Complex.exp_ne_zero _)
    simp only [form,point,toLp_fst,toLp_snd]
    fun_prop
  exact hm.smul hc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- Unitary equivalence to the explicit Euclidean Schrödinger model. -/
theorem stone_von_neumann (S : System (canonical X) H) (h : S.Regular)
    (hi : S.Irreducible) :
    ∃ U : H ≃ₗᵢ[ℂ] Space X, ∀ a v, U (S.W a v) = (system X).W a (U v) := by
  have pos := Metric.measure_ball_pos volume (0 : X) (show (0:ℝ) < 1 from one_pos)
  have fin : volume (Metric.ball (0 : X) 1) < ⊤ := measure_ball_lt_top
  let : Nontrivial (Space X) := by
    apply nontrivial_of_ne (indicatorConstLp 2 measurableSet_ball fin.ne (1 : ℂ)) 0
    intro e
    have t := congrArg (fun u : Space X => ‖u‖) e
    have p := ENNReal.toReal_pos pos.ne' fin.ne
    simp only [norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0) ENNReal.ofNat_ne_top,
      norm_one, one_mul, norm_zero,measureReal_def] at t
    exact (Real.rpow_pos_of_pos p _).ne' t
  exact S.unique (system X) h hi regular irreducible

end
end Theory.Weyl.Model
