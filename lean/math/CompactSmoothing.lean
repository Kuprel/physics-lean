import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Local smoothing and unitary characters

Convolving a compactly supported integrable function with a normalized
smooth bump produces a Schwartz function. The character integral changes
by a factor bounded by one which tends to one as the support shrinks.
An open relation between two compact supports survives smoothing.
-/
namespace Theory.CompactSmoothing
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution SchwartzMap Pointwise

theorem integrable_mul {E : Type*} [MeasurableSpace E] (μ : Measure E) (χ : E → ℂ)
    {f : E → ℂ} (hcχ : AEStronglyMeasurable χ μ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hf : Integrable f μ) : Integrable (fun x => f x * χ x) μ :=
  hf.norm.mono' (hf.1.mul hcχ) (ae_of_all μ fun x => by rw [norm_mul,hχ,mul_one])

variable {E : Type*} [NormedAddCommGroup E]

/-- The two radii stay in a fixed ratio so that Lebesgue differentiation applies. -/
def bump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (n+1 : ℝ) / 2, 1 / (n+1 : ℝ), by positivity, half_lt_self (by positivity)⟩

theorem radius : Tendsto (fun n => (bump (E := E) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The tolerance is uniform in the two points, including when different
smoothing radii are used on the two sides. -/
theorem open_relation {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    {R : E → E → Prop} (ho : IsOpen {p : E × E | R p.1 p.2})
    (h : ∀ x ∈ K, ∀ y ∈ L, R x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, (∃ a ∈ K, dist x a < δ) → (∃ b ∈ L, dist y b < δ) → R x y := by
  obtain ⟨δ, pos, sub⟩ := (hK.prod hL).exists_thickening_subset_open ho
    (fun p hp => h p.1 hp.1 p.2 hp.2)
  refine ⟨δ, pos, ?_⟩
  rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
  exact sub (show (x,y) ∈ thickening δ (K ×ˢ L) from mem_thickening_iff.mpr
    ⟨(a,b), ⟨ha,hb⟩, by rw [Prod.dist_eq]; exact max_lt hx hy⟩)

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def smooth (ρ : ContDiffBump (0 : E)) {f : E → ℂ}
    (hi : Integrable f μ) (hc : HasCompactSupport f) : 𝓢(E, ℂ) :=
  ((ρ.hasCompactSupport_normed (μ := μ)).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
    (μ := μ)).toSchwartzMap
      (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.contDiff_normed hi.locallyIntegrable)

variable {μ} {f : E → ℂ} (hi : Integrable f μ) (hc : HasCompactSupport f)

theorem ae_limit :
    ∀ᵐ x ∂μ, Tendsto (fun n => smooth μ (bump n) hi hc x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) radius (Eventually.of_forall fun n => by
      simp only [bump, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), le_refl])
    hi.locallyIntegrable

theorem near (ρ : ContDiffBump (0 : E)) {x : E} (hx : smooth μ ρ hi hc x ≠ 0) :
    ∃ y ∈ Function.support f, dist x y < ρ.rOut := by
  have h := support_convolution_subset (μ := μ) (f := ρ.normed μ) (g := f)
    (ContinuousLinearMap.lsmul ℝ ℝ) hx
  obtain ⟨z,hz,y,hy,rfl⟩ := h
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at hz
  exact ⟨y,hy,by simpa using hz⟩

variable (μ) (χ : E → ℂ)

/-- Fourier multiplier of a normalized bump at a fixed character. -/
def multiplier (ρ : ContDiffBump (0 : E)) : ℂ := ∫ x, ρ.normed μ x • χ x ∂μ

theorem norm_multiplier (hχ : ∀ x, ‖χ x‖ = 1) (ρ : ContDiffBump (0 : E)) :
    ‖multiplier μ χ ρ‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul, hχ, mul_one, Real.norm_of_nonneg (ρ.nonneg_normed _)]
  exact ρ.integral_normed

theorem multiplier_limit {ι : Type*} {u : Filter ι} {ρ : ι → ContDiffBump (0 : E)}
    (hr : Tendsto (fun i => (ρ i).rOut) u (𝓝 0)) (hcχ : Continuous χ) (hz : χ 0 = 1) :
    Tendsto (fun i => multiplier μ χ (ρ i)) u (𝓝 1) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ)
    hr (hcχ.comp continuous_neg) 0
  simpa only [multiplier, convolution_lsmul, Function.comp_apply, zero_sub, neg_neg,
    neg_zero, hz] using h

theorem factor (ρ : ContDiffBump (0 : E)) (hcχ : Continuous χ) (hχ : ∀ x, ‖χ x‖ = 1)
    (ha : ∀ x y, χ (x+y) = χ x * χ y) (hi : Integrable f μ) (hc : HasCompactSupport f) :
    (∫ x, smooth μ ρ hi hc x * χ x ∂μ) = multiplier μ χ ρ * (∫ x, f x * χ x ∂μ) := by
  have hρ : Integrable (fun x => ρ.normed μ x • χ x) μ :=
    ρ.integrable_normed.norm.mono' ((ρ.continuous_normed.smul hcχ).aestronglyMeasurable)
      (ae_of_all μ fun x => by rw [norm_smul,hχ,mul_one])
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hρ
    (integrable_mul μ χ hcχ.aestronglyMeasurable hχ hi))
  apply integral_congr_ae
  refine ae_of_all μ fun x => ?_
  change (∫ y, ρ.normed μ y • f (x-y) ∂μ) * χ x =
    ∫ y, (ρ.normed μ y • χ y) * (f (x-y) * χ (x-y)) ∂μ
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all μ fun y => ?_
  have e := ha y (x-y)
  rw [add_sub_cancel] at e
  dsimp only
  simp only [e,Complex.real_smul]
  ring

end
end Theory.CompactSmoothing
