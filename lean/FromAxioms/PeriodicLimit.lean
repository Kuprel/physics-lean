import FromAxioms.ShellSupport

/-!
# Removing the periodic box

Every box contributes d³k = h₁h₂h₃ per mode with hᵢ = 2π/Lᵢ.
All edges may grow independently. The same Fourier test is evaluated
at each positive-energy mode and on the limiting continuous shell.
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

def modeSum (g : Grid) (m : ℝ) (f : Test) :=
  ∑' n, (g.weight : ℂ) * value m f (g.node n)

theorem decay_snap (g : Grid) {R : ℝ} (hg : ‖g.step‖ ≤ R) (k : K) :
    decay (g.snap k) ≤ (1+R)^4 * decay k := by
  have hR := (norm_nonneg _).trans hg
  have h := (growth g k).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hg _) (by positivity))
  unfold decay
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem energy_mass (m : ℝ) (k : K) : m ≤ energy m k := by
  apply Real.le_sqrt_of_sq_le
  exact le_add_of_nonneg_left (by positivity)

theorem snap_bound {m : ℝ} (hm : 0 < m) (g : Grid) {R : ℝ} (hg : ‖g.step‖ ≤ R)
    (f : Test) (k : K) :
    ‖value m f (g.snap k)‖ ≤ (m⁻¹ * (1+R)^4 * size f) * decay k := by
  have hp := size_pos f
  have hd : 0 ≤ decay (g.snap k) := by unfold decay; positivity
  refine (value_le _ _ _).trans ?_
  calc
    _ ≤ m⁻¹ * ((1+R)^4 * decay k * size f) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact inv_anti₀ hm (by linarith [energy_mass m (g.snap k)])
      · exact mul_le_mul_of_nonneg_right (decay_snap g hg k) hp
    _ = _ := by ring

theorem mode_series {m : ℝ} (hm : 0 < m) (g : Grid) (f : Test) :
    HasSum (fun n => (g.weight : ℂ) * value m f (g.node n))
      (∫ k, value m f (g.snap k)) := by
  exact g.integrate _ ((integrable_decay.const_mul _).mono'
    ((measurable m f).comp g.snap_measurable).aestronglyMeasurable
    (Eventually.of_forall (snap_bound hm g le_rfl f)))

variable {ι : Type*} {u : Filter ι} {g : ι → Grid}

theorem value_limit {m : ℝ} {r : ι → ℝ} (hr : Tendsto r u (𝓝 m)) (f : Test)
    {k : K} {p : ι → K} (hp : Tendsto p u (𝓝 k)) (he : 0 < energy m k) :
    Tendsto (fun i => value (r i) f (p i)) u (𝓝 (value m f k)) := by
  have hc : Continuous (fun z : Mom => energy z.2 z.1) := by unfold energy; fun_prop
  have ha : Tendsto (fun i => energy (r i) (p i)) u (𝓝 (energy m k)) :=
    hc.continuousAt.tendsto.comp (hp.prodMk_nhds hr)
  exact ((ha.const_mul 2).inv₀ (by positivity)).smul
    (f.continuous.continuousAt.tendsto.comp (hp.prodMk_nhds ha))


theorem step_small (hg : Tendsto (fun i => (g i).step) u (𝓝 0)) :
    ∀ᶠ i in u, ‖(g i).step‖ ≤ 1 :=
  hg.norm.eventually (ge_mem_nhds (by simp))

variable [u.IsCountablyGenerated]

theorem infinite_volume (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    {m : ℝ} (hm : 0 < m) (f : Test) :
    Tendsto (fun i => modeSum (g i) m f) u (𝓝 (twoPoint m f)) := by
  simp_rw [modeSum,(mode_series hm _ f).tsum_eq,twoPoint_apply]
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i =>
      ((measurable m f).comp (g i).snap_measurable).aestronglyMeasurable)
    ((step_small hg).mono fun i hi => Eventually.of_forall (snap_bound hm (g i) hi f))
    (integrable_decay.const_mul _) (Eventually.of_forall fun k =>
      value_limit tendsto_const_nhds f (snap_limit hg k) (energy_pos hm k))

/-- The same tempered distribution for every family of rectangular
periodic boxes expanding along all three axes. -/
theorem periodic_vacuum {m : ℝ} (hm : 0 < m) :
    support (twoPoint m) = massShell m ∧
    ∀ (L : ι → K) (h : ∀ n i, 0 < L n i),
      (∀ i, Tendsto (fun n => L n i) u atTop) →
      ∀ f : Test, Tendsto (fun n => modeSum (periodic (L n) (h n)) m f) u
        (𝓝 (twoPoint m f)) :=
  ⟨shell_exact hm,fun _ h hL => infinite_volume (large_box h hL) hm⟩


end
end FromAxioms.PeriodicVacuum
