import physics.Axioms
import physics.ExperimentalConditions
import math.ApproximateDiscrimination
import math.UnsharpObstruction
import physics.UnsharpReadout
import physics.MatrixControlPaths
import physics.SourceReconstruction

open Theory.OperationalProperties

namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateAutomorphisms KadisonWigner StateEffects
open Axioms ExperimentalConditions ModelOperations MatrixControlPaths QuantumPairExample LaboratoryPairs
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

/-- A perfect readout of k+1 states with k positive would already
distinguish its first two preparations perfectly. -/
theorem omissions : TestExtension.Subspaces O := by
  intro k hk x p hx hp read _
  let j : Fin (k+1) := ⟨1,by omega⟩
  have ne : (0 : Fin (k+1)) ≠ j := by simp [j,Fin.ext_iff]
  exact (impossible (hx j) (hx 0) (hp 0) (by rw [read,ite_eq_right ne]) (by rw [read,ite_eq_left rfl])).elim

/-- The states and controls used to verify ClosedControls and PureTransport are the actual
ones in the laboratory, at every positive size. -/
def motion (n : ℕ) : Prop :=
  (⇑(chart (Equiv.refl (Fin n))) '' (O n).states = densities (Fin n)) ∧
  (∀ g, g ∈ (O n).changes ↔ ∃ u, ∀ x, (g x).val = controls n u x.val) ∧
  ClosedControls (controls n) ∧ PureTransport (controls n) (densities (Fin n))

theorem moves_all (n : ℕ) (hn : 1 ≤ n) : motion n :=
  ⟨by rw [states,chart_states],actual n,closed n hn,reversible n⟩

def former_operational : Prop :=
  (∀ n, A1 (O n) ∧ ModelOperations.Sequential ((O n).changes : Set (Module.End ℝ (Space n))) ∧ A2 (O n)) ∧
  (∀ a b (ha : 1 ≤ a) (hb : 1 ≤ b),
    let E := experiment devices (units ha hb)
    A9 E ∧ ConditionalStates E ∧ ConditionalStates (WeightedTables.swap E) ∧ JointOutcomes.Recorded devices ha hb ∧ A11 E) ∧
  (∀ n, 1 ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n),
    ∀ t : ℝ, 0 < t → t < 1 → A3 (O n) (detector e t)) ∧
  (∀ a (ha : 1 ≤ a), ∃ (n : ℕ) (p : Fin n → (O 2).effects),
    BitCoordinates (experiment devices (units ha (by decide))) p ∧
    A6 (experiment devices (units ha (by decide))) p) ∧
  (∀ n, 1 ≤ n → motion n) ∧ Approximation (O 2) ∧
  IdleExtensions (Laboratory.tables laboratory) O ∧
  IdlePlacement.PairAccess (Laboratory.tables laboratory) O QuantumExample.sites pairChanges standard ∧
  TestExtension.Subspaces O

theorem experiments : former_operational := by
  refine ⟨?_,?_,?_,?_,moves_all,approximation 2,?_,?_,omissions⟩
  · exact fun n => ⟨Reconstruction.preparations (menu n).weight _ rfl,
      Reconstruction.composes _,sequential n⟩
  · intro a b ha hb
    exact ⟨independent _ _,condition _ _,reverse_condition _ _,grouped ha hb,tomography _ _⟩
  · intro n hn ι _ _ e t ht lt
    exact readout hn e t ht lt
  · exact fun _ _ => reference devices _ (TestCones.closed_of_complete (MatrixLabs.complete _)) endpoints.1
  · exact DeviceExample.idle_either
  · exact DeviceExample.devices.pair

/-- Frame comparisons use these same preparations and tests. The
elapsed time and distance refer to one set of links. Every finite list
of energies is bounded below. The four signal conditions share one pair. -/
def physical : Prop :=
  (∀ n, A20 (fun (_ : Bool) (x : (O n).states) (e : (O n).effects) => e.val x.val)) ∧
  A21 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) ∧
  A22 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) (fun _ d => d) ∧
  (∀ n, A24 (fun E : Fin n → ℝ => range E)) ∧
  let T := ReconstructionObstruction.neutral
  E1 T ∧ E2 T ∧ E3 T ∧ E4 T

theorem observations : physical :=
  ⟨fun _ _ _ _ _ => rfl,fun _ d => d.val_nonneg,⟨1,one_pos,by simp⟩,
    fun _ _ => (finite_range _).bddBelow,ReconstructionObstruction.observations.2.2.2.2⟩

/-- The laboratory meets the approximation clause and fails BitCompleteness
precisely because its tests never attain the two endpoints. -/
theorem excluded : ¬ BitCompleteness (O 2) := fun h => endpoints.2 h.attain

/-- With the former approximation-only BitCompleteness, all the other sources,
including the strengthened PureTransport, still allow this nontrivial example. -/
theorem approximation_counterexample : former_operational ∧ physical ∧ Nontrivial (O 2).states ∧
    ¬ BitCompleteness (O 2) ∧ ¬ Reconstruction.TestLimits (O 2) ∧
    ¬ BitTestLimits.ClosedTests (O 2) ∧ ¬ QuantumTheory.Reconstructed O 2 :=
  ⟨experiments,observations,endpoints.1,excluded,nonclosure.1,nonclosure.2,failure⟩
end
end Theory.UnsharpLaboratory
