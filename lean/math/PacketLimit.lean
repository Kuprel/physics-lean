import math.PacketDictionary

/-!
# The large-rank limit for the driven states

Use the same current at every rank. Compare states in the full
scalar Hilbert space, with no identification of coordinates outside
the range of the finite-rank unitary.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open SpatialSource ScatteringResponse MatrixOscillator Filter Topology
open scoped InnerProductSpace

def returned (n : ℕ) [NeZero n] (J : Pulse) : Fock :=
  ((toMatrix n).symm (out (matrixFlow n) (smear J (matrixObs n)) (empty n))).val

theorem equal_out (n : ℕ) [NeZero n] (J : Pulse) :
    returned n J = out time (smear J (cutoff (n-1))) ground := by
  rw [returned,← emission,LinearIsometryEquiv.symm_apply_apply]
  exact embed_out (Capped n).subtypeₗᵢ J (scalarObs_cont n) (cutoff_cont _)
    inclusion_time include_probe _

theorem equal_functional (n : ℕ) [NeZero n] (J : Pulse) :
    matrixZ n J = functional time (cutoff (n-1)) ground J := by
  rw [← matched]
  exact embed_functional (Capped n).subtypeₗᵢ J (scalarObs_cont n) (cutoff_cont _)
    inclusion_time include_probe _

theorem outgoing_limit (J : Pulse) :
    Tendsto (fun n : ℕ => returned (n+2) J) atTop (𝓝 (out time (smear J probe) ground)) := by
  apply Tendsto.congr _ (out_limit J time ground (fun n => cutoff_cont (n+1))
    probe_cont (uniform_cutoff (compact J)))
  intro n
  rw [equal_out,show n+2-1 = n+1 by omega]

theorem matrix_limit (J : Pulse) :
    Tendsto (fun n : ℕ => matrixZ (n+2) J) atTop (𝓝 (interiorZ J)) := by
  apply Tendsto.congr _ (functional_limit J time ground (fun n => cutoff_cont (n+1))
    probe_cont (uniform_cutoff (compact J)))
  intro n
  rw [equal_functional,show n+2-1 = n+1 by omega]

end
end Theory.KaluzaKlein
