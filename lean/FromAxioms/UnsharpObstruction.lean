import FromAxioms.UnsharpReadout
import FromAxioms.MatrixControlPaths
import FromAxioms.SourceReconstruction

/-!
# A common pure sector does not guarantee perfect measurements

Use the actual density matrices, unitary controls, product experiments
and noisy tests of one family. All ordered local records are included.
A15–A18 are implications for a complete distinguishing readout. There is
no such readout in this model at any size above one. This is exactly
where the new attainment clause of A12 excludes the example.
-/
namespace FromAxioms.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateAutomorphisms KadisonWigner StateEffects
open SourceNode ModelOperations MatrixControlPaths QuantumPairExample LaboratoryPairs
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

/-- Whatever the chosen coordinates, reconstruction would make at least
one sharp binary test available by pulling back a rank-one projector. -/
theorem sharp {V : Type*} [AddCommGroup V] [Module ℝ V] {R : Operations V}
    {C : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (h : Identifies R C) :
    ∃ x ∈ R.states, ∃ y ∈ R.states, ∃ e ∈ R.effects, e x = 0 ∧ e y = 1 := by
  have prep (i : Fin 2) : basisP i ∈ densities (Fin 2) := ketbra_mem (by simp)
  obtain ⟨x,hx,ex⟩ := h.states.surjOn (prep 1)
  obtain ⟨y,hy,ey⟩ := h.states.surjOn (prep 0)
  have valid : Effect (basisP (0 : Fin 2)) := ⟨(prep 0).1,complement_pure (by simp)⟩
  obtain ⟨e,he,read⟩ := h.test _ valid
  refine ⟨x,hx,y,hy,e,he,?_,?_⟩
  · rw [read _ hx,ex]
    change (basisP (0 : Fin 2) * basisP 1).trace.re = 0
    rw [basisP_eq,basisP_eq,trace_single_mul,one_smul]
    norm_num [Matrix.single_apply]
  · rw [read _ hy,ey]
    change (basisP (0 : Fin 2) * basisP 0).trace.re = 1
    rw [basisP_eq,trace_single_mul,one_smul]
    norm_num [Matrix.single_apply]

theorem impossible {n : ℕ} {x y : Space n} (hx : x ∈ (O n).states) (hy : y ∈ (O n).states)
    {e : Module.Dual ℝ (Space n)} (he : e ∈ (O n).effects) (zero : e x = 0) (one : e y = 1) :
    False := by
  rw [states] at hx hy
  change Allowed e at he
  exact zero_ne_one (((he.2 x hx y hy).1 zero).symm.trans one)

theorem failure : ¬ QuantumTheory.Reconstructed O 2 := by
  rintro ⟨C,h⟩
  obtain ⟨_,hx,_,hy,_,he,zero,one⟩ := sharp h
  exact impossible hx hy he zero one

/-- Two different actual preparations admit arbitrarily accurate
discrimination but have no exact discriminator. -/
theorem endpoints : Nontrivial (O 2).states ∧ ¬ BinaryDiscrimination.Attains (O 2) := by
  obtain ⟨x,hx,y,hy,e,he,zero,one⟩ := sharp (identifies_chart (Equiv.refl (Fin 2)))
  have valid : MapsTo e (O 2).states (Icc (0 : ℝ) 1) := by rw [states]; exact he
  rw [← states] at hx hy
  constructor
  · refine ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun eq => (zero_ne_one : (0 : ℝ) ≠ 1) ?_⟩⟩
    exact zero.symm.trans ((congrArg e (congrArg Subtype.val eq)).trans one)
  · intro attain
    apply Exists.elim (attain x hx y hy ?_)
    · rintro f ⟨hf,h0,h1⟩
      exact impossible hx hy hf h0 h1
    · intro ε hε
      obtain ⟨f,hf,close⟩ := approximation 2 e valid ε hε
      have l := (abs_lt.mp (close x hx)).2
      have r := (abs_lt.mp (close y hy)).1
      exact ⟨f,hf,by linarith,by linarith⟩

/-- Approximation alone supplies neither form of test closure. -/
theorem nonclosure :
    ¬ Reconstruction.TestLimits (O 2) ∧ ¬ BitTestLimits.ClosedTests (O 2) := by
  obtain ⟨x,hx,y,hy,e,he,zero,one⟩ := sharp (identifies_chart (Equiv.refl (Fin 2)))
  have valid : MapsTo e (O 2).states (Icc (0 : ℝ) 1) := by rw [states]; exact he
  rw [← states] at hx hy
  exact ⟨fun closed => impossible hx hy (closed e valid (approximation 2 e valid)) zero one,
    fun closed => impossible hx hy
      ((BitTestLimits.exact_iff (O 2) (approximation 2)).mp closed e valid) zero one⟩

/-- A perfect readout of k+1 states with k positive would already
distinguish its first two preparations perfectly. -/
theorem omissions : TestExtension.Subspaces O := by
  intro k hk x p hx hp read _
  let j : Fin (k+1) := ⟨1,by omega⟩
  have ne : (0 : Fin (k+1)) ≠ j := by simp [j,Fin.ext_iff]
  exact (impossible (hx j) (hx 0) (hp 0) (by rw [read,if_neg ne]) (by rw [read,if_pos rfl])).elim

/-- The states and controls used to verify A10 and A11 are the actual
ones in the laboratory, at every positive size. -/
def motion (n : ℕ) : Prop :=
  (⇑(chart (Equiv.refl (Fin n))) '' (O n).states = densities (Fin n)) ∧
  (∀ g, g ∈ (O n).changes ↔ ∃ u, ∀ x, (g x).val = controls n u x.val) ∧
  A10 (controls n) ∧ A11 (controls n) (densities (Fin n)) (fun _ => ())

theorem moves_all (n : ℕ) (hn : 1 ≤ n) : motion n :=
  ⟨by rw [states,chart_states],actual n,closed n hn,reversible n⟩

def former_operational : Prop :=
  (∀ n, A1 (O n) ∧ A2 ((O n).changes : Set (Module.End ℝ (Space n))) ∧ A3 (O n)) ∧
  (∀ a b (ha : 1 ≤ a) (hb : 1 ≤ b),
    let E := experiment devices (units ha hb)
    A4 E ∧ A5 E ∧ A5 (WeightedTables.swap E) ∧ JointOutcomes.Recorded devices ha hb ∧ A9 E) ∧
  (∀ n, 1 ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n),
    ∀ t : ℝ, 0 < t → t < 1 → A6 (O n) (detector e t)) ∧
  (∀ a (ha : 1 ≤ a), ∃ (n : ℕ) (p : Fin n → (O 2).effects),
    A7 (experiment devices (units ha (by decide))) p ∧
    A8 (experiment devices (units ha (by decide))) p) ∧
  (∀ n, 1 ≤ n → motion n) ∧ Approximation (O 2) ∧
  A13 (Laboratory.tables laboratory) O ∧
  A14 (Laboratory.tables laboratory) O QuantumExample.sites pairChanges standard ∧
  TestExtension.Subspaces O

theorem experiments : former_operational := by
  refine ⟨?_,?_,?_,?_,moves_all,approximation 2,?_,?_,omissions⟩
  · exact fun n => ⟨Reconstruction.preparations (menu n).weight _ rfl,
      Reconstruction.composes _,sequential n⟩
  · intro a b ha hb
    exact ⟨independent _ _,condition _ _,reverse_condition _ _,grouped ha hb,tomography _ _⟩
  · intro n hn ι _ _ e t ht lt
    exact readout hn e t ht lt
  · exact fun _ _ => reference devices _ (TestCones.closed_of_complete (MatrixLabs.complete _))
  · exact DeviceExample.devices.idle
  · exact DeviceExample.devices.pair

/-- Frame comparisons use these same preparations and tests. The
elapsed time and distance refer to one set of links. Every finite list
of energies is bounded below. The four signal conditions share one pair. -/
def physical : Prop :=
  (∀ n, A19 (fun (_ : Bool) (x : (O n).states) (e : (O n).effects) => e.val x.val)) ∧
  A20 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) ∧
  A21 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) (fun _ d => d) ∧
  (∀ n, A22 (fun E : Fin n → ℝ => range E)) ∧
  let T := ReconstructionObstruction.neutral
  A23 T ∧ A24 T ∧ A25 T ∧ A26 T

theorem observations : physical :=
  ⟨fun _ _ _ _ _ => rfl,fun _ d => d.property,⟨1,one_pos,by simp⟩,
    fun _ _ => (finite_range _).bddBelow,ReconstructionObstruction.observations.2.2.2.2⟩

/-- The laboratory meets the approximation clause and fails A12
precisely because its tests never attain the two endpoints. -/
theorem excluded : ¬ A12 (O 2) := fun h => endpoints.2 h.attain

/-- With the former approximation-only A12, all the other sources,
including the strengthened A11, still allow this nontrivial example. -/
theorem approximation_counterexample : former_operational ∧ physical ∧ Nontrivial (O 2).states ∧
    ¬ A12 (O 2) ∧ ¬ Reconstruction.TestLimits (O 2) ∧
    ¬ BitTestLimits.ClosedTests (O 2) ∧ ¬ QuantumTheory.Reconstructed O 2 :=
  ⟨experiments,observations,endpoints.1,excluded,nonclosure.1,nonclosure.2,failure⟩

end
end FromAxioms.UnsharpLaboratory
