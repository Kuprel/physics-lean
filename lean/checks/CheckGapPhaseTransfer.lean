import checks.CheckGapPhaseAxis
import math.ChargeComponents
import CheckMassRate

/-!
# The unselected energy rate controls the time component in each phase

The reflection adjoint in the Wilson reading is removed before
applying the phase identity. No atom of the phase measure is needed.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable (U : Insertion T) (P : Phases T) (i : T.Character)

open Wilson Wilson.ObservablePhases Reflected
open Reflected.EuclideanData (along_time away_good)

theorem energy_pair (E : EuclideanData T) (P : Phases T) {r : ℝ} (p : 0 < r) :
    (∫ j, axisPair (energy P) j r ∂T.phaseMeasure) = E.axisPair E.energy r := by
  have k : WilsonTime.along r ≠ 0 := by
    intro e
    have a := along_time r
    rw [e] at a
    exact p.ne (show (0:ℝ) = r from a)
  rw [axis_mixture _ E.continuum.reconstruction p,E.axis_point _ p,
    show atPoint T E.energy [(0,E.lattice.starToken E.energy)] (WilsonTime.along r) =
      E.density (WilsonTime.along r) from E.adjoint_two k]
  unfold EuclideanData.density EuclideanData.two atPoint
  rw [E.perm_read (away_good k E.energy E.energy) (List.Perm.swap _ _ [])]
  let w : Raw C := [(0,E.energy),(WilsonTime.along r,E.energy)]
  have f : (fun j : Fin 2 => T.project (w.get j).2) = labels (energy P) := by
    funext j
    fin_cases j <;> change T.project E.energy = _
    all_goals rw [EuclideanData.energy,EuclideanData.tensor,E.token_eq]; rfl
  have g : (WithLp.toLp 2 fun j : Fin 2 => (w.get j).1 : Points 2) =
      Trace.points (0,WilsonTime.along r) := by
    apply Trace.unpack.injective
    rfl
  change _ = (T.correlation none (fun j : Fin 2 => T.project (w.get j).2)
    (WithLp.toLp 2 fun j : Fin 2 => (w.get j).1)).re
  rw [f,g]

open Real ChargeDecay MassLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem total_drop (p : 0 < M.energyRate) (n : ℕ) :
    scaledDrop M.energyRate M.energyPair n ≤ exp M.energyRate * M.radialData.Y 1 := by
  have v : 1 ≤ (n+1:ℝ) := by simp
  have y := M.radialData.exponential p le_rfl v
  rw [M.radial_excess (by positivity),MatchedModel.excess] at y
  have b := M.excess_nonneg (show 0 < (↑(n+1:ℕ)+1:ℝ) by positivity)
  rw [MatchedModel.excess] at b
  rw [scaledDrop,defect,observations,observations]
  rw [neg_mul,exp_neg] at y
  rw [mul_comm (exp _),← le_div_iff₀ (exp_pos _),div_eq_mul_inv]
  linarith only [y,b]

theorem phase_rate (p : 0 < M.energyRate) (P : Phases M.hierarchy)
    (i : M.hierarchy.Character) :
    Antitone (scaledDrop M.energyRate (axisPair (energy P) i)) := by
  let := M.properties.1.normalized
  let := M.properties.1.fullSupport
  exact on_phases (f:=axisPair (energy P)) (μ:=M.hierarchy.phaseMeasure)
    (fun _ e => axis_continuous _ M.properties.1 e)
    (fun j => axis_positive _ j M.properties.1 P) (fun _ q => energy_pair M.data P q)
    (Eventually.of_forall (total_drop M p)) i

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.energy_pair
#print axioms WilsonPublicCheck.Charge.total_drop
#print axioms WilsonPublicCheck.Charge.phase_rate
