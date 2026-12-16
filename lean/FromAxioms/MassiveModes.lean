import FromAxioms.ScalarField
import FromAxioms.LocalSpin
import FromAxioms.SpinWave

/-!
# Massive positive-frequency modes

Use the azimuth-integrated shell normalization of `VacuumModes`. With
E = p + q and longitudinal momentum p − q, the squared transverse momentum
is 4pq − m². The shell cutoff commutes with longitudinal boosts. We prove
the hypotheses of the complex boost theorem for this concrete measure.
-/
namespace FromAxioms.MassiveModes
noncomputable section
open Matrix MeasureTheory Set Filter Topology SpectralBoost SpinStatistics
open scoped ComplexConjugate InnerProductSpace

def region (m : ℝ) : Set Mom := {p | 0 < p.1 ∧ 0 < p.2 ∧ m^2 < 4*p.1*p.2}

theorem isOpen_region (m : ℝ) : IsOpen (region m) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const (y := m^2)) (show Continuous (fun p : Mom => 4*p.1*p.2) by fun_prop)))

theorem inside (m : ℝ) : region m ⊆ Ioi 0 ×ˢ Ioi 0 :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem boost_volume {x : ℝ} (hx : 0 < x) :
    Measure.map (boost x) volume = volume := by
  change Measure.map (Prod.map (x * ·) (x⁻¹ * ·)) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
    Real.map_volume_mul_left hx.ne', Real.map_volume_mul_left (inv_ne_zero hx.ne'),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_inv, inv_mul_cancel₀ hx.ne',
    abs_one, ENNReal.ofReal_one, one_smul]

theorem boost_region (m : ℝ) {x : ℝ} (hx : 0 < x) :
    boost x ⁻¹' region m = region m := by
  ext p
  have e : 4 * (x * p.1) * (x⁻¹ * p.2) = 4 * p.1 * p.2 := by
    field_simp
  simp only [mem_preimage,region,mem_ofPred_eq,boost,e,mul_pos_iff_of_pos_left hx,
    mul_pos_iff_of_pos_left (inv_pos.mpr hx)]

theorem restrict_quadrant (m : ℝ) :
    VacuumModes.quadrant.restrict (region m) = volume.restrict (region m) := by
  rw [VacuumModes.quadrant, Measure.prod_restrict, Measure.restrict_restrict
    (isOpen_region m).measurableSet, inter_eq_self_of_subset_left (inside m)]
  rfl

theorem finite (m : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (damp r) (volume.restrict (region m)) := by
  rw [← restrict_quadrant]
  apply Integrable.restrict
  have h := (VacuumModes.two_point (z := -(r:ℂ)*Complex.I) (by simpa using hr) 0).1
  have e : damp r = fun p => ‖VacuumModes.wave (-(r:ℂ)*Complex.I) 0 p‖ := by
    funext p
    rw [VacuumModes.wave, ← Complex.exp_add, Complex.norm_exp, damp, energy]
    congr 1
    simp
    ring
  rw [e]
  exact h.norm

def spectrum (m : ℝ) : Spectrum 0 where
  μ := volume.restrict (region m)
  cone := by
    filter_upwards [ae_restrict_mem (isOpen_region m).measurableSet] with p hp
    exact ⟨hp.1.le, hp.2.1.le⟩
  laplace := fun _ hr => finite m hr
  cov := by
    intro x hx
    have hb : Measurable (boost x) := by unfold boost; fun_prop
    rw [← boost_region m hx, ← Measure.restrict_map hb (isOpen_region m).measurableSet,
      boost_volume hx, boost_region m hx, pow_zero, ENNReal.ofReal_one,one_smul]

theorem positive (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 < mass (spectrum m) r := by
  rw [LocalSpin.nonvanishing _ hr]
  apply mt (congrArg (fun μ : Measure Mom => μ univ))
  change volume.restrict (region m) univ ≠ (0 : Measure Mom) univ
  rw [Measure.restrict_apply_univ, Measure.coe_zero,Pi.zero_apply]
  apply ((isOpen_region m).measure_pos volume _).ne'
  refine ⟨(|m|+1,|m|+1), by positivity, by positivity, ?_⟩
  dsimp
  nlinarith [sq_abs m,abs_nonneg m]


/-- The azimuth drops out for separation along the third axis. -/
def momentum (m θ : ℝ) (p : Mom) : SpinFrame.Four :=
  let ρ := Real.sqrt (4*p.1*p.2 - m^2)
  ![energy p, ρ * Real.cos θ, ρ * Real.sin θ, p.1-p.2]

variable {m : ℝ} {p : Mom}

def shell (hp : p ∈ region m) (θ : ℝ) : Wigner.Shell m where
  momentum := momentum m θ p
  energy_pos := add_pos hp.1 hp.2.1
  on_shell := by
    simp [Wigner.interval, momentum, energy,mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hp.2.2.le)]
    linear_combination (4*p.1*p.2 - m^2) * Real.sin_sq_add_cos_sq θ

theorem mass_pair (hp : p ∈ region m) (θ : ℝ) :
    Real.sqrt (-interval (momentum m θ p)) = |m| ∧
    Real.sqrt (-interval (-momentum m θ p)) = |m| := by
  have h : interval (momentum m θ p) = -m^2 := (shell hp θ).on_shell
  rw [interval_neg, h, neg_neg, Real.sqrt_sq_eq_abs]
  exact ⟨rfl, rfl⟩

def axis (r : ℝ) : SpinFrame.Four := ![0,0,0,r]

theorem shell_phase (hp : p ∈ region m) (θ r : ℝ) :
    SpinWave.phase (axis r) (shell hp θ) =
      Complex.exp (Complex.I*r*((p.1:ℂ)-p.2)) := by
  unfold SpinWave.phase
  congr 1
  simp [axis, shell, momentum, Gauge.metric, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

/-- Covariance of an individual scalar mode in any spin frame. -/
theorem scalar_covariant (A : SpinFrame.Spinor) (k : Wigner.Shell m) (x : SpinFrame.Four) :
    SpinWave.phase (SpinFrame.matrix A *ᵥ x) (A • k) = SpinWave.phase x k := by
  rw [SpinWave.phase, SpinWave.phase, SpinWave.pairing]

end
end FromAxioms.MassiveModes
