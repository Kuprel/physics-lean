import checks.CheckGapThree
import math.ChargePlateau

/-!
# The decay rate of the phase mixture from three consecutive times

Distinct from the selected decay rate, this is precisely the number
that appears in the wall bound. The exceptional phases are retained.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay MassLaplace LaplaceTests Stress Real
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) {m : ℝ}

theorem phase_integrable (P : Phases M.hierarchy) {t : ℝ} (u : 0 < t) :
    Integrable (fun i => axisPair (energy P) i t) M.hierarchy.phaseMeasure := by
  let := M.properties.1.normalized
  exact (axis_continuous _ M.properties.1 u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mixture_varies : Varies M.energyPair := by
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  constructor
  · intro ι s t a p q
    have r (i) (v : i ∈ s) : a i * M.energyPair (t i) =
        ∫ j, a i * axisPair (energy P) j (t i) ∂M.hierarchy.phaseMeasure := by
      erw [integral_const_mul,energy_pair M.data P (p i v)]
      rfl
    erw [Finset.sum_congr rfl r,← integral_finsetSum _ (fun i v =>
      (phase_integrable M P (p i v)).const_mul (a i))]
    exact integral_nonneg fun j => axis_positive (energy P) j M.properties.1 P s t a p q
  intro n
  have e := M.excess_strict (show 0 < (n+1:ℝ) by positivity)
    (show 0 < (↑(n+1:ℕ)+1:ℝ) by positivity) (by rw [Nat.cast_succ]; linarith)
  rw [MatchedModel.excess,MatchedModel.excess,sub_lt_sub_iff_right] at e
  exact sub_pos.mpr e

theorem mixed_lower (p : 0 < M.energyRate) :
    M.energyRate ≤ dropRate M.energyPair := by
  have u := mixture_varies M
  exact u.iff.mpr (convex_frequent (scaled_convex u.law _)
    (Eventually.of_forall (total_drop M p)).frequently)

theorem mixed_rate : dropRate M.energyPair = M.energyRate := by
  have v := mixture_varies M
  apply le_antisymm
  · rcases le_or_gt (dropRate M.energyPair) 0 with q|q
    · exact q.trans M.energyRate_nonneg
    apply (M.radialData.criterion q).mpr
    refine ⟨exp (dropRate M.energyPair)*(M.energyPair 1-M.plateau),?_⟩
    intro h
    obtain ⟨n,b⟩ := (obs_top.eventually h).exists
    apply b
    rw [M.radial_excess (by positivity)]
    exact gap_at_rate v M.plateau_limit n
  rcases M.energyRate_nonneg.eq_or_lt with e|e
  · rw [← e]
    exact v.iff.mpr (anti_zero v.law)
  exact mixed_lower M e

theorem mixture_limit :
    Tendsto (localRate M.energyPair) atTop (𝓝 M.energyRate) :=
  mixed_rate M ▸ (mixture_varies M).tends

theorem mixture_test :
    m ≤ M.energyRate ↔ Antitone (scaledDrop m M.energyPair) := by
  rw [← mixed_rate]
  exact (mixture_varies M).iff

theorem phase_test (P : Phases M.hierarchy) :
    m ≤ M.energyRate ↔ ∀ i, Antitone (scaledDrop m (axisPair (energy P) i)) := by
  let := M.properties.1.normalized
  let := M.properties.1.fullSupport
  rw [mixture_test]
  constructor
  · intro h
    exact on_phases (f:=axisPair (energy P)) (μ:=M.hierarchy.phaseMeasure)
      (fun _ d => axis_continuous _ M.properties.1 d)
      (fun j => axis_positive _ j M.properties.1 P) (fun _ q => energy_pair M.data P q)
      (Eventually.of_forall fun n => h (Nat.zero_le n))
  intro h n j b
  have x (l : ℕ) : (∫ i, scaledDrop m (axisPair (energy P) i) l ∂M.hierarchy.phaseMeasure) =
      scaledDrop m M.energyPair l := by
    simp only [scaledDrop,defect,observations]
    rw [integral_const_mul,integral_sub (phase_integrable M P (by positivity))
      (phase_integrable M P (by positivity)),energy_pair M.data P (by positivity),
      energy_pair M.data P (by positivity)]
    rfl
  have r (l : ℕ) : Integrable (fun i => scaledDrop m (axisPair (energy P) i) l)
      M.hierarchy.phaseMeasure :=
    ((phase_integrable M P (show 0 < (l+1:ℝ) by positivity)).sub
      (phase_integrable M P (show 0 < (↑(l+1:ℕ)+1:ℝ) by positivity))).const_mul _
  rw [← x,← x]
  exact integral_mono (r _) (r _) (fun i => h i b)

theorem pure_rate (s : Subsingleton M.hierarchy.Character) :
    M.energyRate = selectedRate M := by
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  refine le_antisymm ((le_max_left _ _).trans (comparison M).1)
    ((phase_test M P).mpr fun i => ?_)
  rw [s.elim i M.hierarchy.selected]
  exact (varies M).iff.mp le_rfl

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.phase_integrable
#print axioms WilsonPublicCheck.Charge.mixture_varies
#print axioms WilsonPublicCheck.Charge.mixed_lower
#print axioms WilsonPublicCheck.Charge.mixed_rate
#print axioms WilsonPublicCheck.Charge.mixture_limit
#print axioms WilsonPublicCheck.Charge.mixture_test
#print axioms WilsonPublicCheck.Charge.phase_test
#print axioms WilsonPublicCheck.Charge.pure_rate
