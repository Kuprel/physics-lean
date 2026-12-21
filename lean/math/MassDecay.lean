import math.MassLaplace

/-!
# Positive spectral decay and support at a common rate

A positive Laplace representation determines whether an exponential
rate holds, with a closed threshold. Once the support condition is
known, just one short-time bound controls the prefactor at all later
real times.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology

def response (μ : Measure ℝ) (t : ℝ) := ∫ x, Real.exp (-x*t) ∂μ

def spectral (f : ℝ → ℂ) (μ : Measure ℝ) : Prop :=
  regular μ ∧ ∀ t ≥ 1, ‖f t‖ = response μ t

def decays (f : ℝ → ℂ) (δ C t₀ : ℝ) := ∀ t ≥ t₀, ‖f t‖ ≤ C * Real.exp (-δ*t)

variable {μ : Measure ℝ} {f : ℝ → ℂ} {δ C t₀ : ℝ}

theorem regular_of_first (s : μ (Iio 0) = 0) (h : Integrable (weight 0 0) μ) : regular μ := by
  intro n
  apply h.mono' (by unfold weight; fun_prop)
  filter_upwards [supported.mp s] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ weight 0 n x from (Real.exp_pos _).le)]
  exact dominated hx n

theorem spectral.samples (s : spectral f μ) (n : ℕ) :
    ‖f (n+1:ℝ)‖ = value μ 0 n := by
  rw [s.2 _ (by simp)]
  simp only [response,value,weight,zero_sub]

theorem spectral.test (s : spectral f μ) (n : ℕ) :
    ‖f (n+1:ℝ)‖ ≤ C * Real.exp (-δ*(n+1:ℝ)) ↔ value μ δ n ≤ C := by
  have e := shift μ 0 δ n
  rw [zero_add] at e
  rw [e,s.samples,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]

theorem spectral.support (s : spectral f μ) (d : decays f δ C t₀) :
    μ (Iio δ) = 0 := by
  have l : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine support_of_frequent (C := C) s.1 (Eventually.frequently ?_)
  filter_upwards [l.eventually (eventually_ge_atTop t₀)] with n hn
  exact (s.test n).mp (d _ hn)

theorem spectral.envelope (s : spectral f μ) (g : μ (Iio δ) = 0) :
    decays f δ (Real.exp δ * ‖f 1‖) 1 := by
  intro t ht
  rw [s.2 t ht,s.2 1 le_rfl,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    response,response,← integral_mul_const,← integral_const_mul]
  have b : Integrable (fun x => Real.exp δ * Real.exp (-x*1)) μ := by
    refine (s.1.integrable δ 0).congr ?_
    filter_upwards with x
    simp [weight,sub_eq_add_neg,Real.exp_add]
  have u : ∀ᵐ x ∂μ, Real.exp (-x*t) * Real.exp (δ*t) ≤ Real.exp δ * Real.exp (-x*1) := by
    filter_upwards [supported.mp g] with x hx
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  refine integral_mono_ae (b.mono' (by fun_prop) ?_) b u
  filter_upwards [u] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact hx

theorem spectral.decay_iff (s : spectral f μ) :
    μ (Iio δ) = 0 ↔ ∃ C t₀, 0 < C ∧ 0 < t₀ ∧ decays f δ C t₀ := by
  refine ⟨fun h => ⟨Real.exp δ * ‖f 1‖+1,1,by positivity,zero_lt_one,?_⟩,
    fun ⟨_,_,_,_,d⟩ => s.support d⟩
  exact fun t ht => (s.envelope h t ht).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

theorem common_rate {F : ℕ → ℝ → ℂ} {ρ : ℕ → Measure ℝ} {z : ℂ}
    (s : ∀ j, spectral (F j) (ρ j))
    (lim : Tendsto (fun j => F j 1) atTop (𝓝 z)) :
    (∀ᶠ j in atTop, ρ j (Iio δ) = 0) ↔
      ∃ C t₀, 0 < C ∧ 0 < t₀ ∧ ∀ᶠ j in atTop, decays (F j) δ C t₀ := by
  constructor
  · intro g
    refine ⟨Real.exp δ * (‖z‖+1),1,by positivity,zero_lt_one,?_⟩
    filter_upwards [g,lim.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with j h b
    exact fun t ht => ((s j).envelope h t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show ‖F j 1‖ ≤ ‖z‖+1 from le_of_lt b) (Real.exp_pos _).le) (Real.exp_pos _).le)
  rintro ⟨C,t₀,_,_,d⟩
  exact d.mono fun j h => (s j).support h

theorem limit_decay {F : ℕ → ℝ → ℂ} (lim : ∀ t ≥ t₀, Tendsto (fun j => F j t) atTop (𝓝 (f t)))
    (d : ∀ᶠ j in atTop, decays (F j) δ C t₀) : decays f δ C t₀ :=
  fun t ht => le_of_tendsto (lim t ht).norm (d.mono fun _ q => q t ht)

end
end Theory.MassLaplace
