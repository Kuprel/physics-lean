import math.CookCriterion
import math.GaussianDispersion
import math.SchrodingerPotential

/-!
# Wave operators for a compactly supported potential

In dimension greater than two, bounded square-integrable real
multipliers suffice. No smallness hypothesis on the coupling occurs in
the existence proof. Time is the parameter of exp(−itH).
-/
namespace Theory.SchrodingerMath.Scattering
open Stone Interaction Potential Cook FourierTransform MeasureTheory Filter Packets
  Theory.SchrodingerMath.Fourier SchwartzMap Laplacian
open scoped Topology ContDiff
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {v : X → ℝ} {c : ℝ}

/-- The group of the bounded perturbation of the free Laplacian. -/
def perturbed (c : ℝ) (h : Bounded volume v) := stationary (free c) (mult_symm h)

theorem generator_eq (c : ℝ) (h : Bounded volume v) :
    generator (perturbed c h) = addBounded (Free.hamiltonian c) (mult h) :=
  stationary_generator (free c) (mult_symm h)

theorem laplacian (c : ℝ) (h : Bounded volume v) (f : 𝓢(X,ℂ)) :
    (f.toLp 2 volume, (-(c:ℂ)) • (Δ f).toLp 2 volume + mult h (f.toLp 2 volume)) ∈
    (generator (perturbed c h)).graph := by
  rw [generator_eq,add_graph,add_sub_cancel_right]
  exact Free.laplace_graph c f

theorem interaction_integrable (hd : 2 < Module.finrank ℝ X) (hc : 0 < c)
    (h : Bounded volume v) (hv : MemLp v 2 volume) (a : X) :
    Integrable (fun t => ‖mult h ((free c).U t (packet a))‖) := by
  let r : ℝ := (Module.finrank ℝ X : ℝ)/2
  have hr : 1 < r := by
    unfold r
    have : (2:ℝ) < (Module.finrank ℝ X : ℝ) := by exact_mod_cast hd
    linarith
  have hu := ((mult h).continuous.comp ((free c).strong (packet a))).norm
  apply ((envelope_integrable c hr).mul_const ‖hv.toLp v‖).mono' hu.aestronglyMeasurable
  filter_upwards with t
  rw [norm_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_ae h ((free c).U t (packet a)),hv.coeFn_toLp,decay hc t a]
    with x hx hy hz
  rw [Function.comp_apply,hx,hy,norm_mul,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem wave_operators (hd : 2 < Module.finrank ℝ X) (hc : 0 < c)
    (h : Bounded volume v) (hv : MemLp v 2 volume) :
    ∃ Wp Wm : Space X →ₗᵢ[ℂ] Space X,
      WaveOperator (free c) (perturbed c h) atTop Wp ∧
      WaveOperator (free c) (perturbed c h) atBot Wm :=
  criterion (free c) (perturbed c h) (mult_symm h) (generator_eq c h)
    packet Packets.total (interaction_integrable hd hc h hv)

abbrev Three := EuclideanSpace ℝ (Fin 3)

theorem bounded {v : X → ℝ} (hv : Continuous v) (hk : HasCompactSupport v) :
    Bounded volume v := by
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuous hv
  exact ⟨hv.measurable,C,Eventually.of_forall fun x => (Real.norm_eq_abs _).symm.le.trans (hc x)⟩

theorem scaled {V : Three → ℝ} (hV : Continuous V) (hk : HasCompactSupport V) (l : ℝ) :
    Bounded volume (fun x => l * V x) :=
  bounded (continuous_const.mul hV) hk.mul_left

/-- The requested three-dimensional case for every real coupling.
The parameter s is any positive scale. -/
theorem three_dimensional {V : Three → ℝ} (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) (l : ℝ) :
    let c := s^2/(2*m)
    let G := perturbed c (scaled hV.continuous hk l)
    ∃ Wp Wm : Space Three →ₗᵢ[ℂ] Space Three,
      WaveOperator (free c) G atTop Wp ∧ WaveOperator (free c) G atBot Wm := by
  apply wave_operators (by simp [Three]) (by positivity)
  exact (continuous_const.mul hV.continuous).memLp_of_hasCompactSupport hk.mul_left

/-- Both time directions use the same change of scale. -/
theorem scaled_limits {V : Three → ℝ} (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) (l : ℝ) :
    let c := s^2/(2*m)
    let F := free (X := Three) c
    let G := perturbed c (scaled hv.continuous hk l)
    ∃ Wp Wm : Space Three →ₗᵢ[ℂ] Space Three, ∀ x,
      Tendsto (fun t => G.U (-(t/s)) (F.U (t/s) x)) atTop (𝓝 (Wp x)) ∧
      Tendsto (fun t => G.U (-(t/s)) (F.U (t/s) x)) atBot (𝓝 (Wm x)) := by
  obtain ⟨Wp,Wm,hp,hn⟩ := three_dimensional hv hk hs hm l
  have inv : Function.RightInverse (fun t : ℝ => t*s) (fun t => t/s) :=
    fun t => mul_div_cancel_right₀ t hs.ne'
  exact ⟨Wp,Wm,fun x => ⟨(clock_iff _ _ (tendsto_id.atTop_div_const hs)
    (tendsto_id.atTop_mul_const hs) inv).mp hp x,
    (clock_iff _ _ (tendsto_id.atBot_div_const hs)
    (tendsto_id.atBot_mul_const hs) inv).mp hn x⟩⟩

end
end Theory.SchrodingerMath.Scattering
