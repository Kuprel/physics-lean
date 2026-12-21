import checks.CheckGapSampling
import checks.CheckBoostScalar
import math.ChargeRatios

/-!
# One selected correlation and the physical threshold

The differences all have strict sign. Their logarithmic ratios have a
monotone limit, which equals the sharp threshold for the single field.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay MassLaplace LaplaceTests Stress Real
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) {m : ℝ}

def selectedPair (t : ℝ) :=
  (M.hierarchy.correlation (some M.hierarchy.selected)
    (fun _ : Fin 2 => ⟨4,M.hierarchy.stress timeAxis timeAxis⟩)
    (Trace.points (0,WilsonTime.along t))).re

theorem selected_eq (P : Phases M.hierarchy) :
    selectedPair M = axisPair (energy P) M.hierarchy.selected := rfl

theorem full_excludes (p : m ≤ Motion.threshold M) : excludes M.hierarchy m := by
  intro f
  refine measure_mono_null_ae (t:=∅) ?_ (measure_empty (μ:=energyLaw M.hierarchy (created M.hierarchy f)))
  filter_upwards [Motion.spectral_bound M (created M.hierarchy f)] with E h
  intro w
  rcases h with rfl|u
  · exact (lt_irrefl _ w.1)
  exact w.2.not_ge (p.trans u)

theorem field_bound (g : excludes M.hierarchy m) : m ≤ 2*Motion.threshold M := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  linarith only [(Motion.gap_iff M).mp (transfer M.properties.1 P g)]

theorem field_iff :
    excludes M.hierarchy m ↔ Antitone (scaledDrop m (selectedPair M)) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  rw [selected_eq M P]
  refine ⟨fun q => sample_limit _ _ M.properties.1 ((sample_iff M.properties.1 P).mp q),?_⟩
  intro d
  apply of_real_tests
  intro f
  have w := smear_gap (energy P) P M.properties.1 d f
  unfold Insertion.law Insertion.state at w
  rw [energy_label] at w
  exact w

theorem varies : Varies (selectedPair M) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  have p : Positive (selectedPair M) := axis_positive (energy P) _ M.properties.1 P
  refine ⟨p,drop_pos p ⟨2*Motion.threshold M + 1,fun a => ?_⟩⟩
  exact (lt_add_one _).not_ge (field_bound M ((field_iff M).mpr a))

def selectedRate := dropRate (selectedPair M)

theorem strict_drop (n : ℕ) : 0 < rawDrop (selectedPair M) n := (varies M).pos n

theorem decreasing : Antitone (localRate (selectedPair M)) := (varies M).decreasing

theorem rate_limit :
    Tendsto (localRate (selectedPair M)) atTop (𝓝 (selectedRate M)) := (varies M).tends

theorem rate_iff : m ≤ selectedRate M ↔ excludes M.hierarchy m :=
  (varies M).iff.trans (field_iff M).symm

theorem comparison :
    max M.energyRate (Motion.threshold M) ≤ selectedRate M ∧
      selectedRate M ≤ 2*Motion.threshold M := by
  refine ⟨max_le ((rate_iff M).mpr (density_exclusion M))
    ((rate_iff M).mpr (full_excludes M le_rfl)),?_⟩
  exact field_bound M ((rate_iff M).mp le_rfl)

theorem positive_iff : 0 < selectedRate M ↔ 0 < Motion.threshold M := by
  have j := comparison M
  exact ⟨fun p => by linarith only [j.2,p],fun p => p.trans_le ((le_max_right _ _).trans j.1)⟩

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.selectedPair
#print axioms WilsonPublicCheck.Charge.selected_eq
#print axioms WilsonPublicCheck.Charge.full_excludes
#print axioms WilsonPublicCheck.Charge.field_bound
#print axioms WilsonPublicCheck.Charge.field_iff
#print axioms WilsonPublicCheck.Charge.varies
#print axioms WilsonPublicCheck.Charge.selectedRate
#print axioms WilsonPublicCheck.Charge.strict_drop
#print axioms WilsonPublicCheck.Charge.decreasing
#print axioms WilsonPublicCheck.Charge.rate_limit
#print axioms WilsonPublicCheck.Charge.rate_iff
#print axioms WilsonPublicCheck.Charge.comparison
#print axioms WilsonPublicCheck.Charge.positive_iff
