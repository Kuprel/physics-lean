import math.QuantumNewton

/-!
# What the scattering calculation predicts at separated points

V denotes only the leading quantum contribution. The assumptions
connect it to perturbative Einstein scattering. They make no assertion
that an individual quantum of the gravitational field has been detected.
-/
namespace Theory.GravityCut
noncomputable section
open Real Filter Topology Set MeasureTheory FourierTransform QEDCoulomb
open scoped SchwartzMap ContDiff

abbrev separated : Set Space := ({0} : Set Space)ᶜ

theorem test_product {V g : Space → ℝ} (hv : ContinuousOn V separated)
    (hg : Continuous g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ separated) :
    Integrable (fun x => g x • V x) := by
  have h := (hg.continuousOn.smul (hv.mono hs)).integrableOn_compact
    (μ := volume) (show IsCompact (tsupport g) from hk)
  have e : (tsupport g).indicator (fun x => g x • V x) = (fun x => g x • V x) := by
    apply indicator_eq_self.mpr
    exact Function.support_subset_iff'.mpr fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← e]
  exact h.integrable_indicator (isClosed_tsupport g).measurableSet

theorem separation {V W : Space → ℝ} (hv : ContinuousOn V separated)
    (hw : ContinuousOn W separated)
    (h : ∀ φ : 𝓢(Space, ℂ), ∀ r > 0, (∀ x, ‖x‖ < r → φ x = 0) →
      (∫ x, V x • φ x) = ∫ x, W x • φ x) :
    EqOn V W separated := by
  have ho : IsOpen separated := isClosed_singleton.isOpen_compl
  have e : ∀ᵐ x ∂volume, x ∈ separated → V x - W x = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hv.sub hw).locallyIntegrableOn ho.measurableSet) ?_
    intro g hg hk hs
    have hz : 0 ∉ tsupport g := fun hx => hs hx rfl
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (isClosed_tsupport g).isOpen_compl 0 hz
    let φ : 𝓢(Space, ℂ) := (hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have he := h φ r hr (by
      intro x hx
      change (g x : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from
        hb (mem_ball_zero_iff.mpr hx)),Complex.ofReal_zero])
    have t (A : Space → ℝ) : (∫ x, A x • φ x) = ((∫ x, g x • A x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x => by
        change A x • (g x : ℂ) = ((g x • A x : ℝ) : ℂ)
        rw [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,mul_comm])
    rw [t,t,Complex.ofReal_inj] at he
    simp only [smul_sub]
    rw [integral_sub (test_product hv hg.continuous hk hs)
      (test_product hw hg.continuous hk hs),he,sub_self]
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr
    (e.mono fun _ hx ht => sub_eq_zero.mp (hx ht))) ho hv hw

structure Scattering (G ℏ c u v : ℝ) (V : Space → ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  logCoefficient : ℝ
  matched : Tendsto (subtracted G u v) (𝓝[>] 0) (𝓝 logCoefficient)
  continuous : ContinuousOn V separated
  born : ∀ φ : 𝓢(Space, ℂ), ∀ r > 0, (∀ x, ‖x‖ < r → φ x = 0) →
    (∫ x, V x • φ x) =
      ∫ k, (ℏ/c^3*logCoefficient * log ((2*π*‖k‖)^2/scale^2)) • (𝓕 φ) k

variable {G ℏ c u v : ℝ} {V : Space → ℝ}

theorem leading (hu : 0 < u) (hv : 0 < v) (hc : 0 < c)
    (m : Scattering G ℏ c u v V) {x : Space} (hx : x ≠ 0) :
    V x = tree G u v ‖x‖ * relative G ℏ c ‖x‖ := by
  have h : ContinuousOn (fun y : Space => tree G u v ‖y‖ * relative G ℏ c ‖y‖) separated := by
    unfold tree relative
    refine (ContinuousOn.div₀ continuousOn_const (by fun_prop)
      (fun y hy => norm_ne_zero_iff.mpr (show y ≠ 0 from hy))).mul
      (ContinuousOn.div₀ continuousOn_const (by fun_prop) ?_)
    intro y hy
    have := norm_pos_iff.mpr (show y ≠ 0 from hy)
    positivity
  exact separation m.continuous h (fun φ r hr he =>
    (m.born φ r hr he).trans (potential hu hv m.matched ℏ c hr he m.scale_pos)) hx

theorem quantum_newton (hG : 0 < G) (hu : 0 < u) (hv : 0 < v) (hc : 0 < c)
    (m : Scattering G ℏ c u v V) {x : Space} (hx : x ≠ 0) :
    V x / (-G*u*v/‖x‖) = 41*G*ℏ/(10*π*c^3*‖x‖^2) := by
  have h : -G*u*v/‖x‖ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hG.ne') hu.ne') hv.ne') (norm_ne_zero_iff.mpr hx)
  rw [leading hu hv hc m hx,tree,relative,mul_div_cancel_left₀ _ h]

end
end Theory.GravityCut
