import math.D3Time
import math.D3TraceAction
import math.TraceDuality

/-!
# A cyclic field dictionary for constrained brane waves

Use the signed brane rules to define arbitrary ordered words.
Close the fields on their cyclic span. The graph probes match
for every compact source, and fix the entire unitary uniquely.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator HamiltonianDictionary
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

theorem word_match (w : List (Letter N)) : transform N (response w) = matrixState w := by
  rw [response,unitary_image,word_matrix]
  rfl

theorem cyclic (N : ℕ) [NeZero N] : CyclicIsometry.Total (response (N := N)) := by
  intro x h
  apply (transform N).injective
  rw [map_zero]
  apply matrix_total N
  intro w
  rw [← word_match,LinearIsometryEquiv.inner_map_map,h]

theorem core (N : ℕ) [NeZero N] : FieldGraph.Core (response (N := N)) flip where
  cyclic := cyclic N
  adjoint a l r := by
    rw [← (transform N).inner_map_map,← (transform N).inner_map_map (response l),
      word_match,word_match,word_match,word_match]
    exact (matrix_core N).adjoint a l r

theorem moments (w : List (Letter N)) :
    FieldGraph.value response w = FieldGraph.value matrixState w := by
  rw [FieldGraph.value,FieldGraph.value,← word_match,← word_match,
    LinearIsometryEquiv.inner_map_map]

theorem implements (N : ℕ) [NeZero N] :
    FieldGraph.Implements response matrixState (flow N) (matrixFlow N) (transform N) :=
  ⟨FieldGraph.of_words (core N) (matrix_core N) word_match,HamiltonianDictionary.transport time⟩

theorem field_domains (a : Letter N) (x : Space N) :
    x ∈ (FieldGraph.field response a).domain ↔
      transform N x ∈ (FieldGraph.field matrixState a).domain :=
  (implements N).field_domains a x

theorem fields (N : ℕ) [NeZero N] :
    CyclicDictionary.Dictionary (FieldGraph.probe response) (FieldGraph.probe matrixState)
      (groundState N) (empty N) (transform N) :=
  (FieldGraph.corresponds_iff (core N) (matrix_core N)).mp (implements N).1

def functional (J : Current N) := CompactDrive.functional (flow N)
  (probes response) (groundState N) J

theorem sources (J : Current N) : functional J = matrixZ J := by
  rw [functional,matrixZ,← empty_match]
  exact CompactDrive.matching _ _ _ time (fields N).2

theorem normalized (N : ℕ) [NeZero N] :
    functional (N := N) (CompactDrive.silent _) = 1 ∧
    matrixZ (n := N) (CompactDrive.silent _) = 1 := by
  rw [sources]
  exact ⟨(zero_current N).1,(zero_current N).1⟩

theorem dictionary (N : ℕ) [NeZero N] :
    CyclicDictionary.Duality (groundState N) (empty N)
      (HamiltonianDictionary.action (flow N)) (HamiltonianDictionary.action (matrixFlow N))
      (FieldGraph.probe response) (FieldGraph.probe matrixState)
      (functional (N := N)) (matrixZ (n := N)) :=
  ⟨transform N,empty_match N,time,(fields N).2,sources⟩

theorem unique (N : ℕ) [NeZero N] :
    ∃! U : Space N ≃ₗᵢ[ℂ] MatrixSpace N,
      FieldGraph.Implements response matrixState (flow N) (matrixFlow N) U :=
  ((FieldGraph.graph_duality (core N) (matrix_core N)).mp (dictionary N)).1

end
end Theory.Giant.Sea
