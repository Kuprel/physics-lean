import physics.MatrixApplications
import physics.FiniteQubit

set_option autoImplicit false

/-!
# The premises of the finite reconstruction hold on the matrix family

The applications in `MatrixReconstructionInputs` and `MatrixApplications`
pass each premise to P5, P11 and P14. Here the premises themselves are
the conclusions, so the statements alone show that they hold together.
The same normalized presentation also satisfies the premises of P6, P8
and P9, and the matrix experiments satisfy those of P2.
-/
namespace Theory.ReconstructionModel
noncomputable section
open QuantumCone QuantumOperations QuantumTheory Reconstruction Axioms FiniteData

/-- The laboratories that the finite reconstruction builds from a
normalized presentation of the matrix family. -/
abbrev presentedLabs {n : ℕ} {p : Fin n → (family 2).effects}
    (D : Normalized family MatrixNormalized.data p) :=
  FiniteData.labs family MatrixNormalized.data D.weighted D.marginals D.ports D.frequencies
    D.determined

/-- Every premise of P5 holds on the matrix family. A normalized
presentation exists, and each one satisfies the remaining premises:
closure of the bit and pair controls, A2 on large registers, A3 for the
joint cells, bit and pair transport, bit completeness, both idle positions,
the one-step omissions and A19 for finite chains. -/
theorem premises :
    (∃ (n : ℕ) (p : Fin n → (family 2).effects),
      Nonempty (Normalized family MatrixNormalized.data p)) ∧
    ∀ (n : ℕ) (p : Fin n → (family 2).effects) (D : Normalized family MatrixNormalized.data p),
      ClosedControls.devices (family 4) ∧ FiniteRecords.LargeBefore family ∧
      (∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (family k).effects, ∀ f ∈ (family 2).effects,
        A3 (family (k*2)) (JointOutcomes.table (presentedLabs D) hk (by decide) e f)) ∧
      ClosedControls.devices (family 2) ∧ BitTransport family ∧
      PairTransport family MatrixNormalized.data ∧ BitCompleteness (family 2) ∧
      IdleSlots (Laboratory.tables (presentedLabs D)) family ∧
      TestExtension.Embeddings family ∧ A19.finite family :=
  ⟨MatrixNormalized.normalized,fun _ _ D => ⟨MatrixNormalized.closed (by decide),
    MatrixNormalized.before,MatrixNormalized.cells D,MatrixNormalized.closed (by decide),
    MatrixNormalized.bitMotion,MatrixNormalized.pairMotion,MatrixControlPaths.bit.2.2,
    MatrixNormalized.slots D,MatrixNormalized.omissions,NestedOmissions.quantum⟩⟩

/-- The two clock laws of P11 hold for a qubit rotating at unit speed.
With `premises` these are all the premises of P11 at two levels. -/
theorem clock_premises :
    A20 (Clock.readings (QubitClock.path id)) ∧
      A23.readings (family 2)
        (fun t => Clock.operator (family 2) (Clock.interval (QubitClock.path id) 0 t)) :=
  ⟨QubitClock.stationary (LinearMap.id : ℝ →ₗ[ℚ] ℝ),
    fun x hx e he => (QubitClock.regular continuous_id x hx e he).measurable⟩

/-- The omitted-outcome faces used by P6 and P8. -/
theorem measurement_faces : MeasurementMixtures.Faces family :=
  TestExtension.faces family
    ((TestExtension.embeddings_iff family NestedOmissions.quantum).mp MatrixNormalized.omissions)

/-- Apply P6 to the normalized matrix presentation. -/
theorem bit_ball :
    ∃ K : (quantumSystem 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (family 2) K := by
  obtain ⟨_,p,⟨D⟩⟩ := MatrixNormalized.normalized
  exact FiniteData.three_dimensional_bit_ball family MatrixNormalized.data D.weighted
    D.marginals D.ports D.frequencies D.determined p D.comparison_laws.1 D.comparison_laws.2
    (MatrixNormalized.cells D) (MatrixNormalized.closed (by decide)) MatrixNormalized.bitMotion
    MatrixControlPaths.bit.2.2 (MatrixNormalized.slots D 0) measurement_faces

/-- Apply P8 to the normalized matrix presentation. -/
theorem bloch :
    ∃ K : (quantumSystem 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (family 2) K ∧ BitBall.QubitReadings (family 2) K := by
  obtain ⟨_,p,⟨D⟩⟩ := MatrixNormalized.normalized
  exact FiniteData.bloch_ball_qubit family MatrixNormalized.data D.weighted
    D.marginals D.ports D.frequencies D.determined p D.comparison_laws.1 D.comparison_laws.2
    (MatrixNormalized.cells D) (MatrixNormalized.closed (by decide)) MatrixNormalized.bitMotion
    MatrixControlPaths.bit.2.2 (MatrixNormalized.slots D 0) measurement_faces

/-- Apply P9 to the normalized matrix presentation. The apparatus keeps
the matrix operations and the Kronecker tables. -/
theorem pair_trace :
    ∃ s : Apparatus.{0} quantumSystem (family 2).changesˣ (family 4).changesˣ,
      observed s.m.D = family ∧
      (∀ a b ha hb, (s.m.T a b ha hb).table = MatrixNormalized.data.table a b) ∧
      FiniteData.pairReadings family s := by
  obtain ⟨_,p,⟨D⟩⟩ := MatrixNormalized.normalized
  exact FiniteData.pair_trace_rule family MatrixNormalized.data D.weighted
    D.marginals D.ports D.frequencies D.determined p D.comparison_laws.1 D.comparison_laws.2
    (MatrixNormalized.closed (by decide)) (MatrixNormalized.cells D)
    (MatrixNormalized.closed (by decide)) MatrixNormalized.bitMotion MatrixControlPaths.bit.2.2
    (MatrixNormalized.slots D 0) MatrixNormalized.omissions NestedOmissions.quantum
    MatrixNormalized.pairMotion

/-- Apply P2 to the measured bit of any experiments. -/
theorem bit_state_ball_of {F : ℕ → StateCount.System} {G H : Type*} [Group G] [Group H]
    (E : Experiments F G H) :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E.m.Space)),
      (F 2).count = 1 + Module.finrank ℝ E.m.Space ∧ BitBall.Represents (observed E.m.D 2) K :=
  E.m.bit_state_ball E.ρ E.bitControl E.a11 E.a6 (BinarySubspaces.of_subspaces _ E.rem)

set_option maxHeartbeats 400000 in
/-- Apply P2 to the measured bit of the matrix experiments. -/
theorem bit_state_ball :
    ∃ E : Experiments.{0} quantumSystem (family 2).changesˣ (family 4).changesˣ,
      observed E.m.D = family ∧
      ∃ K : (quantumSystem 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E.m.Space)),
        (quantumSystem 2).count = 1 + Module.finrank ℝ E.m.Space ∧
          BitBall.Represents (observed E.m.D 2) K := by
  obtain ⟨E,same⟩ := MatrixNormalized.experiments
  exact ⟨E,same,bit_state_ball_of E⟩

end
end Theory.ReconstructionModel
