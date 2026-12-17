import FromAxioms.ScalarAxioms
import FromAxioms.SignalWitness
import FromAxioms.TimeRealization

/-!
# Detection on the field domain

The connected function of the operators is the boundary cumulant.
Compact approximation leaves a nonzero value. In particular a
one-field state is a genuine excitation orthogonal to the vacuum.
-/
namespace FromAxioms.TimeExcitation
open Filter Topology WightmanDomain
open TimeRealization (Space)
open ScalarTransfer (Model)
open BulkDistribution (Test)
open SectionDecay (Tests)
open SmearFourth (Weak)
open ScalarAxioms (moment cumulant)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A)

def φ := scalar M (TimeWords.multilinear A)

theorem eval (l : List Test) : moment (Ω M) (φ A M) l = TimeWords.W A l :=
  vacuum_value M l

theorem two (F : Tests 4) (i j : Fin 4) :
    TimeBoost.form A 2 (SignalPairs.pair F i j) = TimeWords.W A [F i,F j] := by
  rw [TimeBoost.read,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem four (F : Tests 4) :
    TimeBoost.form A 4 F = TimeWords.W A [F 0,F 1,F 2,F 3] := by
  rw [TimeBoost.read,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem connected (F : Tests 4) :
    cumulant (Ω M) (φ A M) F = SignalPairs.connected A F := by
  simp only [cumulant,eval,SignalPairs.connected,SignalPairs.fourth,four,two]

theorem continuous : Continuous (SignalPairs.connected A) := by
  have e (i j : Fin 4) : Continuous (fun F : Tests 4 => SignalPairs.pair F i j) := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_apply i
    exact continuous_apply j
  have d (i j : Fin 4) := (map_continuous (TimeBoost.form A 2)).comp (e i j)
  exact ((((map_continuous (TimeBoost.form A 4)).sub ((d 0 1).mul (d 2 3))).sub
    ((d 0 2).mul (d 1 3))).sub ((d 0 3).mul (d 1 2)))

theorem interacting (h : 2*t ≤ UniformClustering.radius) :
    ScalarAxioms.Interacting (Ω M) (φ A M) := by
  obtain ⟨F,p⟩ := SignalWitness.nonzero A h
  let G : ℕ → Tests 4 := fun n i => PlaneFocus.truncate (F i) n
  have d : Tendsto G atTop (𝓝 F) := tendsto_pi_nhds.mpr fun i => PlaneFocus.tendsto (F i)
  obtain ⟨n,e⟩ := (((continuous A).tendsto F).comp d).eventually (eventually_ne_nhds p) |>.exists
  refine ⟨G n,fun i => PlaneFocus.compact _ _,?_⟩
  rw [connected]
  exact e

theorem centered (f : Test) : moment (Ω M) (φ A M) [f] = 0 :=
  (eval A M _).trans (SignalWitness.centered A f)

theorem excited (h : 2*t ≤ UniformClustering.radius) :
    ∃ f : Test, (φ A M f (Ω M)).val ≠ 0 ∧ ⟪(Ω M).val,(φ A M f (Ω M)).val⟫_ℂ = 0 := by
  obtain ⟨F,_,p⟩ := interacting A M h
  refine ⟨F 3,fun b => ?_,centered A M _⟩
  have a : φ A M (F 3) (Ω M) = 0 := Subtype.ext b
  exact p (by simp [cumulant,moment,ScalarAxioms.create,a])

end
end FromAxioms.TimeExcitation
