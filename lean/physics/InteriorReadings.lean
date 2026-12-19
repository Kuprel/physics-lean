import physics.Axioms
import math.InteriorReadings
import physics.ExperimentalConditions
import physics.LocalVacuumCyclicity

namespace Theory.InteriorReadings
noncomputable section
open MeasureTheory TranslationSpectrum LocalVacuumCyclicity CyclicIsometry Axioms ExperimentalConditions
open scoped InnerProductSpace

variable {P H B I J G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] [CompleteSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Data P H} {d : B → StrongDual ℝ P} {x : H}
  {A : I → H →L[ℂ] H} {localOps : J → H →L[ℂ] H} {room : J → ℝ}
  {s : G → Set ℝ} {vac : B → ℝ} {prep : B → ℝ → ℕ → ℝ → Prop}

/-- The reference state has unit norm and is fixed by every clock. -/
theorem stationary_vacuum (weight : E49 D d x) :
    ‖D.vacuum d x‖ = 1 ∧ ∀ b (t : ℝ), D.T (t • d b) (D.vacuum d x) = D.vacuum d x :=
  ⟨D.vacuum_norm d x weight,D.vacuum_stationary d x⟩

variable [Nonempty B] (inside : InteriorSources D d A localOps room)
  (weight : E49 D d x)
  (weak : SourceApproximation D d A (fun L : H →L[ℂ] H => L) (D.vacuum d x))
  (floor : A24 s) (copies : ∀ b, A25 s (vac b) (D.readings (d b)) (prep b))

include inside weight weak floor copies in
/-- Approximation by translated sources is tested on bounded operators.
Their global orbit is total because it contains all rank-one probes.
The spectral lower bound and repeatability supply positive energy. -/
theorem reeh_schlieder :
    (Submodule.span ℂ (Set.range fun j => localOps j (D.vacuum d x))).topologicalClosure = ⊤ := by
  obtain ⟨unit,fixed⟩ := stationary_vacuum weight
  have nonzero : D.vacuum d x ≠ 0 := by
    intro h
    simp [h] at unit
  exact LocalVacuumCyclicity.reeh_schlieder D d A _ localOps
    (spectrum_of_repeatability D d floor copies)
    (generates weak.idle weak.dense (total_operators _ nonzero))
    (fits weak.idle inside.source inside.combine inside.transport fixed)

include inside weight weak floor copies in
/-- In particular the local vectors distinguish every linear probe. -/
theorem cyclic_of_repeatability : Total (fun j => localOps j (D.vacuum d x)) := by
  intro y hy
  have h : (Submodule.span ℂ (Set.range fun j => localOps j (D.vacuum d x))).topologicalClosure ≤
      (innerSL ℂ y).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ y).isClosed_ker
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => ?_)
    exact inner_eq_zero_symm.mp (hy j)
  rw [reeh_schlieder inside weight weak floor copies] at h
  exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (h (Submodule.mem_top (x := y))))

end
end Theory.InteriorReadings
