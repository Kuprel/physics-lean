import math.RuelleTransfer

/-!
# Smooth momentum filters for an arbitrary nondegenerate pairing

Use Hilbert coordinates for Fourier inversion. The frequency map includes
the sign and the factor of 2π, and the change between the product and
Hilbert norms preserves volume. A compact smooth plateau in frequency
gives a rapidly decreasing spacetime test.
-/
namespace Theory.Ruelle.World
open MeasureTheory Filter SpectralCharacters Set Metric
open SchwartzMap FourierTransform
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

abbrev Plane := WithLp 2 Event
def axes : Plane ≃L[ℝ] Event := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Velocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : World H)

def pairing : Plane →L[ℝ] Event →L[ℝ] ℝ :=
  W.frame.toLinearMap.toContinuousLinearMap.comp axes.toContinuousLinearMap

def frequencyMap : Event →L[ℝ] Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((-2 * Real.pi)⁻¹ • W.pairing.flip)

theorem phase (p : Event) (a : Plane) : -2 * Real.pi * ⟪a, W.frequencyMap p⟫_ℝ =
    W.frame a.ofLp p := by
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
  change -2 * Real.pi * ((InnerProductSpace.toDual ℝ Plane)
    ((InnerProductSpace.toDual ℝ Plane).symm (((-2 * Real.pi)⁻¹ • W.pairing.flip) p))) a = _
  rw [LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by have := Real.pi_pos; positivity), one_mul]
  rfl

theorem frequency_bijective : Function.Bijective W.frequencyMap := by
  have h : Function.Injective W.frequencyMap := by
    intro p q he
    obtain ⟨u,_,hu⟩ := exists_dual_vector'' ℝ (p-q)
    obtain ⟨a,rfl⟩ := W.frame.surjective u
    have hp (r : Event) : -2 * Real.pi * ⟪axes.symm a, W.frequencyMap r⟫_ℝ = W.frame a r :=
      W.phase r (axes.symm a)
    rw [map_sub, ← hp p, ← hp q, he, sub_self] at hu
    exact sub_eq_zero.mp (norm_eq_zero.mp hu.symm)
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := W.frequencyMap.toLinearMap) axes.toLinearEquiv.finrank_eq.symm).mp h⟩

def frequency : Event ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective W.frequencyMap.toLinearMap W.frequency_bijective).toContinuousLinearEquiv

theorem inversion (g : 𝓢(Plane,ℂ)) (p : Event) :
    W.symbol (compCLMOfContinuousLinearEquiv ℂ axes.symm (𝓕⁻ g)) p = g (W.frequency p) := by
  rw [symbol, ← (WithLp.volume_preserving_ofLp ℝ Velocity).integral_comp
    axes.toHomeomorph.measurableEmbedding]
  have hi : (𝓕 (𝓕⁻ g : 𝓢(Plane,ℂ)) : 𝓢(Plane,ℂ)) = g := by simp
  conv_rhs => rw [← hi, fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  change (𝓕⁻ g) a * e (W.frame a.ofLp) p =
    Complex.exp ((-2 * Real.pi * ⟪a, W.frequencyMap p⟫_ℝ : ℝ) * Complex.I) • (𝓕⁻ g) a
  rw [W.phase, smul_eq_mul, mul_comm]
  rfl

theorem plateau (p : Event) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(Event,ℂ), (∀ᶠ q in 𝓝 p, W.symbol f q = 1) ∧
      ∀ q ∉ ball p ε, W.symbol f q = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp
    (W.frequency.symm.continuousAt (x := W.frequency p)) ε hε
  let b : ContDiffBump (W.frequency p) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g : 𝓢(Plane,ℂ) := postcompCLM Complex.ofRealCLM
    (b.hasCompactSupport.toSchwartzMap (b.contDiff (n := ⊤)))
  refine ⟨compCLMOfContinuousLinearEquiv ℂ axes.symm (𝓕⁻ g), ?_, ?_⟩
  · have hu := W.frequency.continuous.continuousAt.tendsto (x := p)
    filter_upwards [hu.eventually (closedBall_mem_nhds _ b.rIn_pos)] with q hq
    rw [W.inversion]
    change (b (W.frequency q) : ℂ) = 1
    rw [b.one_of_mem_closedBall hq, Complex.ofReal_one]
  · intro q hq
    rw [W.inversion]
    change (b (W.frequency q) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    apply le_of_not_gt
    intro hlt
    exact hq (by simpa only [mem_ball, ContinuousLinearEquiv.symm_apply_apply] using h hlt)

end
end Theory.Ruelle.World
