import math.SchrodingerFree

/-!
# Pointwise free Schrödinger equation

L² convergence alone does not imply convergence at a single point.
Differentiate Fourier inversion directly, dominating the derivative by
the integrable Fourier transform of the initial spatial derivative.
-/
namespace Theory.SchrodingerMath.Free
noncomputable section
open MeasureTheory Filter Complex FourierTransform SchwartzMap Laplacian
open Theory.SchrodingerMath.Fourier Multiplier
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A Schwartz packet represented by an ordinary function at each time. -/
def wave (c : ℝ) (f : 𝓢(X, ℂ)) (t : ℝ) : 𝓢(X, ℂ) := packet (frequency c) f t

theorem initial (c : ℝ) (f : 𝓢(X, ℂ)) : wave c f 0 = f := by
  have h : 𝓕 (wave c f 0) = 𝓕 f := by
    ext x
    rw [wave,packet_spectrum (growth c)]
    simp [phase]
  simpa only [fourierInv_fourier_eq] using congrArg (fun g : 𝓢(X, ℂ) => 𝓕⁻ g) h

private def kernel (x ξ : X) := exp (↑(2 * Real.pi * ⟪ξ,x⟫_ℝ) * I)

private theorem inversion (f : 𝓢(X, ℂ)) (x : X) : (∫ ξ, kernel x ξ * 𝓕 f ξ) = f x := by
  have e : (𝓕⁻ (𝓕 f)) x = f x := by rw [fourierInv_fourier_eq]
  rw [fourierInv_coe,Real.fourierInv_eq'] at e
  exact e

private theorem integrable (f : 𝓢(X, ℂ)) (x : X) :
    Integrable (fun ξ => kernel x ξ * 𝓕 f ξ) := by
  have h : Continuous (kernel x) := by
    unfold kernel
    fun_prop
  have hi : Integrable (fun ξ => 𝓕 f ξ) (volume : Measure X) := (𝓕 f).integrable
  apply hi.norm.mono' (h.mul (𝓕 f).continuous).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Pi.mul_apply,norm_mul,kernel,norm_exp_ofReal_mul_I,one_mul]

private theorem velocity (c : ℝ) (f : 𝓢(X, ℂ)) (t : ℝ) (ξ : X) :
    𝓕 ((-I) • spatial c (wave c f t)) ξ =
      -I * phase (frequency c ξ) t * 𝓕 (spatial c f) ξ := by
  rw [fourier_smul,smul_apply,smul_eq_mul,symbol,wave,packet_spectrum (growth c),symbol]
  ring

/-- Strong pointwise derivative at every pair of coordinates. -/
theorem pointwise (c : ℝ) (f : 𝓢(X, ℂ)) (t : ℝ) (x : X) :
    HasDerivAt (fun s => wave c f s x) (I * c * Δ (⇑(wave c f t)) x) t := by
  let g (s : ℝ) : 𝓢(X, ℂ) := (-I) • spatial c (wave c f s)
  let a (s : ℝ) (ξ : X) := kernel x ξ * 𝓕 (wave c f s) ξ
  let b (s : ℝ) (ξ : X) := kernel x ξ * 𝓕 (g s) ξ
  have bound (ξ : X) (s : ℝ) : ‖b s ξ‖ ≤ ‖𝓕 (spatial c f) ξ‖ := by
    unfold b g
    rw [velocity]
    rw [norm_mul,kernel,norm_exp_ofReal_mul_I,one_mul]
    simp [phase_norm]
  have rate (ξ : X) (s : ℝ) : HasDerivAt (fun u => a u ξ) (b s ξ) s := by
    have val (u : ℝ) : 𝓕 (wave c f u) ξ = phase (frequency c ξ) u * 𝓕 f ξ :=
      packet_spectrum (growth c) f u ξ
    unfold a b g
    simp_rw [val]
    rw [velocity,symbol]
    refine (((phase_rate (frequency c ξ) s).mul_const (𝓕 f ξ)).const_mul (kernel x ξ)).congr_deriv ?_
    ring
  have d : HasDerivAt (fun s => ∫ ξ, a s ξ) (∫ ξ, b t ξ) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := a) (F' := b)
      (s := Set.univ) univ_mem
      (Eventually.of_forall fun s => (integrable (wave c f s) x).aestronglyMeasurable)
      (integrable (wave c f t) x) (integrable (g t) x).aestronglyMeasurable
      (Eventually.of_forall fun ξ s _ => bound ξ s) (𝓕 (spatial c f)).integrable.norm
      (Eventually.of_forall fun ξ s _ => rate ξ s)).2
  have ha (s : ℝ) : (∫ ξ, a s ξ) = wave c f s x := inversion _ _
  have hb : (∫ ξ, b t ξ) = g t x := inversion _ _
  simp_rw [ha,hb] at d
  refine d.congr_deriv ?_
  rw [show g t = (-I) • spatial c (wave c f t) from rfl,spatial,smul_apply,smul_apply,
    ← Complex.coe_smul,ofReal_neg,smul_eq_mul,smul_eq_mul,laplacian_apply]
  ring

/-- A classical solution for every Schwartz initial value, with the
same trajectory as the Hilbert space construction. -/
theorem schrodinger_pde (c : ℝ) (f : 𝓢(X, ℂ)) :
    ∃ ψ : ℝ → 𝓢(X, ℂ), ψ 0 = f ∧
      PDE c (fun t => (ψ t).toLp 2 volume) ∧ ∀ (t : ℝ) (x : X),
        DifferentiableAt ℝ (fun s => ψ s x) t ∧
        I * deriv (fun s => ψ s x) t = -(c : ℂ) * Δ (⇑(ψ t)) x := by
  refine ⟨wave c f,initial c f,?_,fun t x => ⟨(pointwise c f t x).differentiableAt,?_⟩⟩
  · rw [pde_iff_weak]
    have e : (fun t => (wave c f t).toLp 2 volume) =
        fun t => (evolution (growth c)).U t (f.toLp 2 volume) := funext (invariant (growth c) f)
    rw [e]
    exact weak_orbit _ _
  · rw [(pointwise c f t x).deriv,← mul_assoc,← mul_assoc,I_mul_I,neg_one_mul]

end
end Theory.SchrodingerMath.Free
