import math.StoneVonNeumann
import math.SchrodingerFree

/-!
# Free Gaussian packets

Integral and L² inversion agree on their common domain. In frequency
space the modulations of a single nonvanishing Gaussian are total.
-/
namespace Theory.SchrodingerMath.Packets
open Complex MeasureTheory SchwartzMap FourierTransform Real Filter Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem inversion (f : Space X) (hf : Integrable (⇑f)) :
    ⇑(𝓕⁻ f : Space X) =ᵐ[volume] (𝓕⁻ (⇑f) : X → ℂ) := by
  have hc : Continuous (𝓕⁻ (⇑f) : X → ℂ) :=
    VectorFourier.fourierIntegral_continuous (L := -(innerₗ X)) continuous_fourierChar
      continuous_inner.neg hf
  have test (φ : 𝓢(X,ℂ)) :
      (∫ x, φ x • (𝓕⁻ f : Space X) x) = ∫ x, φ x • 𝓕⁻ (⇑f) x := by
    rw [← Lp.toTemperedDistribution_apply,← Lp.fourierInv_toTemperedDistribution_eq,
      TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,fourierInv_coe]
    have hflip : (-innerₗ X).flip = -innerₗ X := by
      ext a b
      exact congrArg Neg.neg (real_inner_comm a b)
    simpa only [hflip] using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ X))
      (μ := volume) (ν := volume)
      continuous_fourierChar continuous_inner.neg φ.integrable hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hk
  have h : HasCompactSupport (ofRealCLM ∘ g) := hk.comp_left rfl
  simpa using test (h.toSchwartzMap (ofRealCLM.contDiff.comp hg))

theorem full_modulations (u : Space X) (hu : ∀ᵐ x, u x ≠ 0) :
    CyclicIsometry.Total (fun p : X => (Weyl.Model.system X).W (Weyl.Model.point 0 p) u) := by
  intro v hv
  have e (p : X) : 𝓕 (fun x => ⟪u x,v x⟫_ℂ) p = 0 := by
    rw [← Weyl.Model.modulated_inner,hv]
  apply Lp.ext
  filter_upwards [Weyl.Model.fourier_injective_zero (L2.integrable_inner _ _) e,hu,
    Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hx hne hz
  rw [hz,Pi.zero_apply]
  rw [RCLike.inner_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_right ((map_ne_zero _).mpr hne)

def seed (x : X) := cexp (-(1:ℂ) * (↑‖x‖ : ℂ)^2)

theorem seed_mem : MemLp (seed : X → ℂ) 2 volume := by
  have a : Integrable (seed : X → ℂ) := by
    unfold seed
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0 < (1:ℂ).re by simp) 0 (0:X)
  apply (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr
  apply a.norm.mono' (a.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  have h : ‖seed x‖ ≤ 1 := by
    rw [seed,Complex.norm_exp,Real.exp_le_one_iff]
    simp [← Complex.ofReal_pow]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_of_le_one_right (norm_nonneg _) h

def basic (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] : Space X :=
  seed_mem.toLp seed

def packet (a : X) : Space X :=
  𝓕⁻ ((Weyl.Model.system X).W (Weyl.Model.point 0 a) (basic X))

theorem total : CyclicIsometry.Total (packet : X → Space X) := by
  have nz : ∀ᵐ x, basic X x ≠ 0 := by
    filter_upwards [seed_mem.coeFn_toLp] with x hx
    rw [basic,hx]
    exact Complex.exp_ne_zero _
  intro v hv
  have z : (𝓕 v : Space X) = 0 := by
    apply full_modulations (basic X) nz
    intro a
    have e := hv a
    rw [← Lp.inner_fourier_eq,packet,fourier_fourierInv_eq] at e
    exact e
  simpa using congrArg (fun f : Space X => (𝓕⁻ f : Space X)) z

def width (c t : ℝ) : ℂ := 1 + Complex.ofReal (t * (c * (2*π)^2)) * I

theorem width_pos (c t : ℝ) : 0 < (width c t).re := by
  simp only [width,add_re,mul_I_re,ofReal_im,neg_zero,add_zero,one_re,zero_lt_one]

def profile (a : X) (b : ℂ) (ξ : X) :=
  cexp (-b * (↑‖ξ‖ : ℂ)^2 + 2 * π * I * ↑⟪a,ξ⟫_ℝ)

theorem profile_integrable (a : X) {b : ℂ} (hb : 0 < b.re) : Integrable (profile a b) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb _ a

def free (c : ℝ) : Stone.Flow (Space X) := evolution (Free.growth c)

theorem transformed (c t : ℝ) (a : X) :
    ⇑(𝓕 ((free c).U t (packet a)) : Space X) =ᵐ[volume] profile a (width c t) := by
  have h := Fourier.spectrum (Free.growth c) (packet a) t
  rw [packet,fourier_fourierInv_eq] at h
  filter_upwards [h,Weyl.Model.modulation a (basic X),seed_mem.coeFn_toLp] with ξ hx h1 h2
  unfold free packet
  rw [hx,h1,basic,h2,seed,Multiplier.phase,Free.frequency,profile,width,← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem free_packet (c t : ℝ) (a : X) :
    ⇑((free c).U t (packet a)) =ᵐ[volume] fun x =>
      ((π : ℂ) / width c t) ^ ((Module.finrank ℝ X : ℂ) / 2) *
        cexp (- (π : ℂ)^2 * (↑‖a - (-x)‖ : ℂ)^2 / width c t) := by
  let f : Space X := 𝓕 ((free c).U t (packet a))
  have h : ⇑f =ᵐ[volume] profile a (width c t) := transformed c t a
  have hi : Integrable (⇑f) := (profile_integrable a (width_pos c t)).congr h.symm
  have e : (𝓕⁻ f : Space X) = (free c).U t (packet a) := fourierInv_fourier_eq _
  filter_upwards [inversion f hi] with x hx
  rw [← e,hx,Real.fourierInv_eq_fourier_neg,Real.fourier_congr_ae h]
  exact fourier_gaussian_innerProductSpace' (width_pos c t) _ _

end
end Theory.SchrodingerMath.Packets
