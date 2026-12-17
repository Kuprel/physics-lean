import FromAxioms.StripAverage

/-!
# Separation by modulated strip averages

Modulating the kernel by all real frequencies retains the entire
continuous function. Iterating the averaging uses two independent
frequencies, so ordinary Fourier inversion suffices at each stage.
-/
namespace FromAxioms.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

def kernel (θ t : ℝ) : ℂ := w t * exp (θ * axis t)

theorem kernel_norm (θ t : ℝ) : ‖kernel θ t‖ = ‖w t‖ := by
  simp [kernel,norm_exp,axis]

theorem kernel_cont (θ : ℝ) : Continuous (kernel θ) :=
  w_cont.mul (by unfold axis; fun_prop)

def sample (θ : ℝ) (g : ℝ → ℂ) : ℂ := ∫ t, kernel θ t * g t

def mean (φ : ℝ) (g : ℝ → ℂ) (s : ℝ) : ℂ := sample φ (fun t => g (s+t))

variable {g h : ℝ → ℂ}

theorem Bounded.shift (a : Bounded g) (s : ℝ) : Bounded (fun t => g (s+t)) := by
  obtain ⟨C,hC⟩ := a.bound
  exact ⟨a.cont.comp (continuous_const.add continuous_id'),C,fun _ => hC _⟩

theorem Bounded.mul (a : Bounded g) (c : ℂ) : Bounded (fun t => c * g t) := by
  obtain ⟨C,hC⟩ := a.bound
  refine ⟨continuous_const.mul a.cont,‖c‖ * C,fun t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

theorem Bounded.add (a : Bounded g) (b : Bounded h) :
    Bounded (fun t => g t + h t) := by
  obtain ⟨A,hA⟩ := a.bound
  obtain ⟨B,hB⟩ := b.bound
  exact ⟨a.cont.add b.cont,A+B,fun t => (norm_add_le _ _).trans (add_le_add (hA t) (hB t))⟩

theorem Bounded.kernel_int (a : Bounded g) (θ : ℝ) :
    Integrable (fun t => kernel θ t * g t) := by
  refine a.integrable.norm.mono' ((kernel_cont θ).mul a.cont).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul,kernel_norm,norm_mul]

theorem sample_add (θ : ℝ) (a : Bounded g) (b : Bounded h) :
    sample θ (fun t => g t + h t) = sample θ g + sample θ h := by
  simp only [sample,mul_add,integral_add (a.kernel_int θ) (b.kernel_int θ)]

theorem sample_sub (θ : ℝ) (a : Bounded g) (b : Bounded h) :
    sample θ (fun t => g t - h t) = sample θ g - sample θ h := by
  simp only [sample,mul_sub,integral_sub (a.kernel_int θ) (b.kernel_int θ)]

theorem sample_mul (θ : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    sample θ (fun t => c * f t) = c * sample θ f := by
  unfold sample
  simp_rw [mul_left_comm (kernel θ _) c, integral_const_mul]

theorem Bounded.mean (a : Bounded g) (θ : ℝ) : Bounded (mean θ g) := by
  obtain ⟨C,hC⟩ := a.bound
  have p (s : ℝ) : ∀ᵐ t, ‖kernel θ t * g (s+t)‖ ≤ ‖w t‖ * C := by
    filter_upwards with t
    rw [norm_mul,kernel_norm]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine ⟨?_,∫ t, ‖w t‖ * C,fun s =>
    norm_integral_le_of_norm_le (w_int.norm.mul_const C) (p s)⟩
  unfold StripIntegral.mean sample
  exact continuous_of_dominated (bound:=fun t => ‖w t‖ * C)
    (fun s => ((kernel_cont θ).mul (a.shift s).cont).aestronglyMeasurable)
    p (w_int.norm.mul_const C) (ae_of_all _ fun _ =>
      continuous_const.mul (a.cont.comp (continuous_id'.add continuous_const)))

theorem separate (a : Bounded g) (h : ∀ θ, sample θ g = 0) : ∀ t, g t = 0 := by
  let f : ℝ → ℂ := fun t => w t * g t
  have e : 𝓕 f = 0 := by
    funext q
    rw [Real.fourier_real_eq_integral_exp_smul,Pi.zero_apply,← h (-2 * π * q)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [smul_eq_mul,kernel,axis,f,ofReal_mul]
    rw [show (↑(-2 : ℝ) * ↑π * ↑t * ↑q * I : ℂ) =
      ↑(-2 : ℝ) * ↑π * ↑q * (↑t * I) by ring]
    ring
  have inv := (show Continuous f from w_cont.mul a.cont).fourierInv_fourier_eq
    a.integrable (by rw [e]; exact integrable_zero ..)
  have zero : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by
    funext t
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    simp
  rw [e,zero] at inv
  intro t
  exact (mul_eq_zero.mp (show w t * g t = 0 from congrFun inv.symm t)).resolve_left (w_ne t)

theorem two_separate (a : Bounded g) (b : Bounded h)
    (e : ∀ θ φ, sample θ (mean φ g) = sample θ (mean φ h)) : ∀ t, g t = h t := by
  have q (φ : ℝ) : mean φ g 0 = mean φ h 0 := by
    apply sub_eq_zero.mp
    exact separate ((a.mean φ).sub (b.mean φ)) (fun θ => by
      rw [sample_sub θ (a.mean φ) (b.mean φ),e,sub_self]) 0
  have r (φ : ℝ) : sample φ g = sample φ h := by simpa [mean] using q φ
  exact fun t => sub_eq_zero.mp (separate (a.sub b) (fun φ => by
    rw [sample_sub φ a b,r,sub_self]) t)

end
end FromAxioms.StripIntegral
