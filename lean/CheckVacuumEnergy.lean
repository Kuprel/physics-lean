import FromAxioms.VacuumEnergy
import UnsolvedTargets

/-!
# The vacuum-energy-gravity target

The input interval is fixed first. Use its lower endpoint for Λ. The
time and cutoff limits below are the two instruments of the exact solution
in VacuumEnergy.model. The separate covariance check covers both matter
equations and the metric equation. See VacuumEnergy.md for the scope.
-/
open FromAxioms VacuumEnergy Set

theorem vacuum_energy_gravity {lo hi G M : ℝ} (hlo : 0 < lo) (hne : lo ≤ hi)
    (hG : 0 < G) (hM : 0 < M) :
    ∃ H χ : ℝ, 0 < H ∧ 3*H^2 = lo ∧ 0 < χ ∧ H*χ < 1 ∧
      ∀ vac : ℝ → ℝ, UnsolvedTargets.vacuumEnergy
        (lateRate G M H vac χ) (response G M H vac) lo hi := by
  obtain ⟨H, χ, hH, hχ, hball, he, hJ, _, _, _, _, test⟩ :=
    model hG hM hlo (show lo ∈ Icc lo hi from ⟨le_rfl, hne⟩)
  refine ⟨H, χ, hH, he, hχ, hball, fun vac => ⟨H, hH, hJ, fun shift => ?_⟩⟩
  obtain ⟨_, limit, _, positive⟩ := test vac shift
  exact ⟨limit, positive.ne'⟩

/-- One concrete G, M and a divergent vacuum density. -/
theorem quartic_vacuum_target {lo hi : ℝ} (hlo : 0 < lo) (hne : lo ≤ hi) :
    Filter.Tendsto cutoffEnergy Filter.atTop Filter.atTop ∧
    ∃ H χ, UnsolvedTargets.vacuumEnergy
      (lateRate 1 1 H (-cutoffEnergy) χ) (response 1 1 H (-cutoffEnergy)) lo hi := by
  obtain ⟨H, χ, _, _, _, _, test⟩ := vacuum_energy_gravity hlo hne zero_lt_one zero_lt_one
  exact ⟨divergent, H, χ, test _⟩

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
