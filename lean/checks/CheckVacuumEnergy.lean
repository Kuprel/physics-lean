import math.VacuumEnergy

/-!
# Classical null dust benchmark

Choose Λ at the lower endpoint of the input interval and measure the
response of a radiation shell. This choice leaves the physical value
of the cosmological constant undetermined.
-/
open Theory VacuumEnergy Set Filter
open scoped Topology

theorem vacuum_energy_gravity {lo hi G M : ℝ} (hlo : 0 < lo) (hne : lo ≤ hi)
    (hG : 0 < G) (hM : 0 < M) :
    ∃ H χ : ℝ, 0 < H ∧ 3*H^2 = lo ∧ 3*H^2 ∈ Icc lo hi ∧ 0 < χ ∧ H*χ < 1 ∧
      ∀ (vac : ℝ → ℝ) (shift : ℝ), Tendsto (lateRate G M H vac χ shift) atTop (𝓝 H) ∧
        response G M H vac shift = G*M ∧ 0 < response G M H vac shift := by
  obtain ⟨H, χ, hH, hχ, hball, he, hJ, _, _, _, _, test⟩ :=
    model hG hM hlo (show lo ∈ Icc lo hi from ⟨le_rfl, hne⟩)
  exact ⟨H, χ, hH, he, hJ, hχ, hball, fun vac shift => (test vac shift).2⟩

/-- One concrete G, M and a divergent vacuum density. -/
theorem quartic_vacuum_target {lo hi : ℝ} (hlo : 0 < lo) (hne : lo ≤ hi) :
    Tendsto cutoffEnergy atTop atTop ∧
    ∃ H χ : ℝ, 0 < H ∧ 3*H^2 ∈ Icc lo hi ∧
      ∀ shift, Tendsto (lateRate 1 1 H (-cutoffEnergy) χ shift) atTop (𝓝 H) ∧
        response 1 1 H (-cutoffEnergy) shift = 1 := by
  obtain ⟨H, χ, hH, _, hJ, _, _, test⟩ := vacuum_energy_gravity hlo hne zero_lt_one zero_lt_one
  refine ⟨divergent, H, χ, hH, hJ, fun shift => ?_⟩
  obtain ⟨limit, mass, _⟩ := test (-cutoffEnergy) shift
  exact ⟨limit, by simpa using mass⟩

#print axioms VacuumSource.metric_variation
#print axioms VacuumSource.shift
#print axioms VacuumSource.shift_iff
#print axioms VacuumSource.covariance
#print axioms Vaidya.Data.einstein_tensor
#print axioms VacuumPulse.solution
#print axioms VacuumPulse.total_mass
#print axioms VacuumExpansion.differentials
#print axioms VacuumExpansion.spacelike
#print axioms VacuumExpansion.late_metric
#print axioms VacuumEnergy.lorentzian
#print axioms VacuumEnergy.fixes_background
#print axioms VacuumEnergy.exterior
#print axioms VacuumEnergy.model
#print axioms vacuum_energy_gravity
#print axioms quartic_vacuum_target
