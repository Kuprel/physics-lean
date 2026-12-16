import FromAxioms.FermiThermal

/-!
# Linear low-temperature heat capacity at fixed volume and particle number

Use dimensionless temperature t = k_B T/E_F. On the fixed-density curve
the derivative of the normalized energy is exactly t times a continuous
factor. Its value at zero uses only the first two moments of K.
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

theorem first_derivative (y : ℝ) : fderiv ℝ first (0,1) (1,y) = π^2/2 := by
  have hi : Integrable (fun x => x*K x) := by
    refine (moment_int 1).mono' (continuous_id.mul K_cont).aestronglyMeasurable ?_
    filter_upwards with x
    simp [abs_of_pos (K_pos x)]
  have hj : Integrable (fun x => x^2*K x) := by simpa using moment_int 2
  rw [first,first_data.applied]
  calc
    _ = ∫ x, ((3/2*y)*(x*K x) + 3/2*(x^2*K x)) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [L_apply,density]
      ring
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
        integral_const_mul,mean_K,variance]
      ring

def factor (μ : ℝ → ℝ) (t : ℝ) := fderiv ℝ first (t,μ t) (1,deriv μ t)

theorem factor_limit {μ} (h : Fixed μ) : Tendsto (factor μ) (𝓝 0) (𝓝 (π^2/2)) := by
  have hd : ContinuousAt (deriv μ) 0 :=
    (h.2.1.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := 1))
  have hc : ContinuousAt (factor μ) 0 :=
    ((first_data.smooth_average.continuous_fderiv one_ne_zero).continuousAt.comp
      (continuousAt_id.prodMk_nhds h.2.1.continuousAt)).clm_apply (continuousAt_const.prodMk_nhds hd)
  simpa [factor,h.1,first_derivative] using hc.tendsto

theorem fixed_derivative {μ} (h : Fixed μ) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => energyMean (s,μ s)) (t * factor μ t) t := by
  filter_upwards [h.2.1.eventually (by simp),eventually_eventually_nhds.mpr h.2.2] with t ht he
  have hp := (hasDerivAt_id' t).prodMk (ht.differentiableAt one_ne_zero).hasDerivAt
  have hd : HasDerivAt (fun s => number (s,μ s)) 0 t :=
    (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he
  have hn : Differentiable ℝ number := count_data.smooth_average.differentiable one_ne_zero
  have hu : Differentiable ℝ energyMean := energy_data.smooth_average.differentiable one_ne_zero
  have hz := ((hn (t,μ t)).hasFDerivAt.comp_hasDerivAt t hp).unique hd
  have hder := (hu (t,μ t)).hasFDerivAt.comp_hasDerivAt t hp
  rw [split_energy,add_apply,smul_apply,
    smul_apply,hz,smul_zero,zero_add] at hder
  exact hder


/-- The derivative of the energy per particle with respect to physical T. -/
def heat (k EF : ℝ) (μ : ℝ → ℝ) (T : ℝ) :=
  deriv (fun s => EF * energyMean (k*s/EF,μ (k*s/EF))) T

theorem heat_limit {μ} (h : Fixed μ) {k EF : ℝ} (hk : 0 < k) (he : 0 < EF) :
    Tendsto (fun T => heat k EF μ T / (π^2*k^2*T/(2*EF))) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun T : ℝ => k*T/EF) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun T : ℝ => k*T/EF) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hf := ((factor_limit h).comp ht).div_const (π^2/2)
  rw [div_self (by positivity : π^2/2 ≠ 0)] at hf
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (fixed_derivative h)] with T hT hd
  have hpos : 0 < T := hT
  have hp := (((hasDerivAt_id' T).const_mul k).div_const EF)
  have hu := (hd.comp T hp).const_mul EF
  unfold heat
  dsimp only [Function.comp_def] at hu ⊢
  rw [hu.deriv]
  field_simp

/-- Three-dimensional spin-½ ideal gas. At fixed density n there exists a
local equilibrium branch through the cold sea and C_V/N ∼ π² k_B² T/(2 E_F). -/
theorem heat_capacity {ℏ n m k : ℝ} (hh : 0 < ℏ) (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) :
    let EF := energy m (pF ℏ n)
    ∃ μ, Fixed μ ∧ Tendsto (fun T => heat k EF μ T / (π^2*k^2*T/(2*EF))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨μ,h,_⟩ := solve_density
  have hp := pF_pos hh hn
  exact ⟨μ,h,heat_limit h hk (by unfold energy; positivity)⟩


end
end FromAxioms.FermiGas
