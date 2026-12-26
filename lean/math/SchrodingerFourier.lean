import math.SchrodingerDomain

/-!
# Fourier evolution and Schwartz tests

For a real dispersion function of temperate growth the Fourier phase
preserves Schwartz functions. Hence a scalar identity on just those
test functions characterizes the solution for every L² initial value.
-/
namespace Theory.SchrodingerMath.Fourier
noncomputable section
open MeasureTheory Filter Complex FourierTransform SchwartzMap Multiplier
open scoped InnerProductSpace

private theorem phase_derivatives (t : ℝ) (n : ℕ) :
    iteratedDeriv n (phase t) = fun r => (-I * t) ^ n * phase t r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext r
    rw [((phase_rate t r).const_mul ((-I * t) ^ n)).deriv,pow_succ]
    simp only [mul_assoc]

theorem phase_temperate (t : ℝ) : (phase t).HasTemperateGrowth := by
  constructor
  · change ContDiff ℝ _ (fun x : ℝ => exp (Complex.ofRealCLM (-(x * t)) * I))
    fun_prop
  · intro n
    refine ⟨0,‖(-I * t) ^ n‖,fun r => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_derivatives,norm_mul,phase_norm,pow_zero]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {ω : X → ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem multiplier_temperate (hw : ω.HasTemperateGrowth) (t : ℝ) :
    (fun ξ => phase (ω ξ) t).HasTemperateGrowth := by
  have eq : (fun ξ => phase (ω ξ) t) = phase t ∘ ω := by
    funext ξ
    simp only [phase,Function.comp_apply,mul_comm t]
  rw [eq]
  exact (phase_temperate t).comp hw

/-- Spatial L² with volume measure. -/
abbrev Space (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] : Type _ :=
  Lp ℂ 2 (volume : Measure X)

def evolution (hw : ω.HasTemperateGrowth) : Stone.Flow (Space X) :=
  Multiplier.flow (Lp.fourierTransformₗᵢ X ℂ) hw.1.continuous.measurable

/-- Formula in frequency space, with almost-everywhere equality at
each time. -/
theorem spectrum (hw : ω.HasTemperateGrowth) (u : Space X) (t : ℝ) :
    ⇑(𝓕 ((evolution hw).U t u) : Space X) =ᵐ[volume] fun ξ => phase (ω ξ) t * 𝓕 u ξ :=
  formula (Lp.fourierTransformₗᵢ X ℂ) hw.1.continuous.measurable t u

/-- The abstract derivative on L² and a Schwartz Fourier multiplier
describe the same operator on these data. -/
theorem on_schwartz (hw : ω.HasTemperateGrowth) (f g : 𝓢(X, ℂ))
    (symbol : ∀ ξ, 𝓕 g ξ = (ω ξ : ℂ) * 𝓕 f ξ) :
    (f.toLp 2 volume,g.toLp 2 volume) ∈ (Stone.generator (evolution hw)).graph := by
  apply (Multiplier.graph (Lp.fourierTransformₗᵢ X ℂ) hw.1.continuous.measurable _ _).mpr
  change ⇑(𝓕 (g.toLp 2 volume) : Space X) =ᵐ[volume] fun ξ => (ω ξ : ℂ) * 𝓕 (f.toLp 2 volume) ξ
  rw [toLp_fourier_eq,toLp_fourier_eq]
  filter_upwards [(𝓕 g).coeFn_toLp two_ne_zero volume,(𝓕 f).coeFn_toLp two_ne_zero volume] with ξ a b
  rw [a,b,symbol]

/-- The evolved Schwartz function. -/
def packet (ω : X → ℝ) (f : 𝓢(X, ℂ)) (t : ℝ) : 𝓢(X, ℂ) :=
  fourierMultiplierCLM ℂ (fun ξ => phase (ω ξ) t) f

theorem packet_spectrum (hw : ω.HasTemperateGrowth) (f : 𝓢(X, ℂ)) (t : ℝ) (ξ : X) :
    𝓕 (packet ω f t) ξ = phase (ω ξ) t * 𝓕 f ξ := by
  rw [packet,fourierMultiplierCLM_apply,fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (multiplier_temperate hw t),smul_eq_mul]

theorem invariant (hw : ω.HasTemperateGrowth) (f : 𝓢(X, ℂ)) (t : ℝ) :
    (packet ω f t).toLp 2 volume = (evolution hw).U t (f.toLp 2 volume) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  apply Lp.ext
  refine EventuallyEq.trans ?_ (spectrum hw (f.toLp 2 volume) t).symm
  change ⇑(𝓕 ((packet ω f t).toLp 2 volume) : Space X) =ᵐ[volume]
    fun ξ => phase (ω ξ) t * 𝓕 (f.toLp 2 volume) ξ
  rw [toLp_fourier_eq,toLp_fourier_eq]
  filter_upwards [(𝓕 (packet ω f t)).coeFn_toLp two_ne_zero volume,
    (𝓕 f).coeFn_toLp two_ne_zero volume] with ξ a b
  rw [a,b,packet_spectrum hw]

/-- The test equation makes no mention of a unitary group, its
generator, or a domain of an unbounded operator. -/
theorem tests (hw : ω.HasTemperateGrowth) (B : 𝓢(X, ℂ) → 𝓢(X, ℂ))
    (symbol : ∀ f ξ, 𝓕 (B f) ξ = (ω ξ : ℂ) * 𝓕 f ξ) (ψ : ℝ → Space X) :
    Weak (Stone.generator (evolution hw)) ψ ↔
      Continuous ψ ∧ ∀ f : 𝓢(X, ℂ), ∀ t, HasDerivAt (fun s => ⟪f.toLp 2 volume,ψ s⟫_ℂ)
        (-I * ⟪(B f).toLp 2 volume,ψ t⟫_ℂ) t := by
  have act (f : 𝓢(X, ℂ)) := on_schwartz hw f (B f) (symbol f)
  constructor
  · refine fun h => ⟨h.continuous,fun f t => ?_⟩
    obtain ⟨z,hz,hb⟩ := (LinearPMap.mem_graph_iff _).mp (act f)
    change z.val = f.toLp 2 volume at hz
    change Stone.generator (evolution hw) z = (B f).toLp 2 volume at hb
    rw [← hz,← hb]
    exact h.scalar z t
  · rintro ⟨hc,hd⟩
    apply (weak_iff_orbit _ _).mpr
    exact dense_tests (evolution hw) (fun f : 𝓢(X, ℂ) => f.toLp 2 volume)
      (fun f => (B f).toLp 2 volume) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
      act (fun f t => ⟨_,invariant hw f t⟩) hc hd

end
end Theory.SchrodingerMath.Fourier
