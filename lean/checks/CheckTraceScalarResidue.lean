import checks.CheckTracePhaseWeight
import checks.CheckEnergyBounds

/-!
# What a scalar particle requires of the Wilson energy spectrum

At the common lower edge, a phase of positive probability forces an
energy atom with a quantitative lower bound on its weight.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress JointShell
open Charge (selectedPair axisPair)
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
  {v : M.hierarchy.H.carrier} {t r s m : ℝ}

theorem scalar_part (j : 0 ≤ r) :
    phaseWeight M * energyValue (scalar (mass M)) r ≤ M.excess (1+r) := by
  have a : Tendsto (fun s : ℝ => 1+s) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ tendsto_id
  have u := ((tendsto_const_nhds (x:=energyValue (scalar (mass M)) r)).sub
    (scalar_zero M)).const_mul (phaseWeight M)
  have k := (tendsto_const_nhds (x:=M.energyPair (1+r))).sub (M.plateau_limit.comp a)
  rw [sub_zero] at u
  refine le_of_tendsto_of_tendsto u k ?_
  filter_upwards [eventually_ge_atTop r] with s v
  exact (mul_le_mul_of_nonneg_left (selected_drop M j v) (phase_nonneg M)).trans
    (phase_drop M (by positivity) (by gcongr))

theorem scalar_total (p : 1 ≤ t) :
    Integrable (fun x => RadialShell.kernel 2 t x / (9*x^4)) (mass M) ∧
    phaseWeight M * (∫ x, RadialShell.kernel 2 t x / (9*x^4) ∂mass M) ≤ M.excess t := by
  let := RadialTrace.sigma (mass_reading M)
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  obtain ⟨w,h⟩ := (energy P).limit M.properties.1 P
  obtain ⟨i,e⟩ := scalar_integral (mass_law M) (jointData M.properties.1 w).pairs_supported
    (scalar_lower M P h) (sub_nonneg.mpr p)
  have b := scalar_part M (sub_nonneg.mpr p)
  rw [e,add_sub_cancel] at b
  rw [add_sub_cancel] at i
  exact ⟨i,b⟩

theorem scalar_floor (p : 1 ≤ t) (m : ℝ) :
    phaseWeight M * ((mass M).real {m} * (RadialShell.kernel 2 t m / (9*m^4))) ≤
      M.excess t := by
  obtain ⟨i,e⟩ := scalar_total M p
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (phase_nonneg M)) e
  rw [← smul_eq_mul,← integral_singleton (f := fun y => RadialShell.kernel 2 t y / (9*y^4))]
  exact setIntegral_le_integral i (ae_of_all _ fun y =>
    div_nonneg (RadialShell.kernel_nonneg _ _ _) (by positivity))

theorem energy_residue (p : 0 < m) (b : m ≤ M.energyRate) :
    phaseWeight M * (mass M).real {m} ≤ 9*m^4 * (Energy.masses M).real {m} := by
  rw [mul_comm (9*m^4),← div_le_iff₀ (by positivity)]
  refine ge_of_tendsto (Energy.single_atom M p.le b) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t q
  rw [le_div_iff₀ (RadialShell.kernel_pos _ (zero_lt_one.trans_le q) p.le)]
  exact le_trans (le_of_eq (by ring)) (scalar_floor M q m)

theorem energy_atom (u : 0 < phaseWeight M) (b : m ≤ M.energyRate)
    (z : component M {m} ≠ 0) : 0 < Energy.masses M {m} := by
  have a := (particle M).mp z
  have p : 0 < m := lt_of_le_of_ne (M.energyRate_nonneg.trans (energy_bound M z))
    (fun e => a.ne' (e ▸ no_massless M))
  have j := energy_residue M p b
  have r := mul_pos u (ENNReal.toReal_pos a.ne' (atom_finite M m))
  by_contra! e
  rw [Measure.real,Measure.real,nonpos_iff_eq_zero.mp e,ENNReal.toReal_zero,mul_zero] at j
  exact r.not_ge j

theorem pure_atom (h : Subsingleton M.hierarchy.Character)
    (z : component M {Motion.threshold M} ≠ 0) :
    0 < Energy.masses M {M.energyRate} := by
  rw [pure_edge M h z]
  exact energy_atom M (by rw [phase_pure M h]; exact zero_lt_one) (pure_edge M h z).ge z

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.scalar_part
#print axioms WilsonPublicCheck.Trace.scalar_total
#print axioms WilsonPublicCheck.Trace.scalar_floor
#print axioms WilsonPublicCheck.Trace.energy_residue
#print axioms WilsonPublicCheck.Trace.energy_atom
#print axioms WilsonPublicCheck.Trace.pure_atom
