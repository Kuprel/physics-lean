import math.PacketTransport

/-!
# Exact finite-rank response to a spacetime current

The dictionary uses transitions between the vacuum and the evaluation
vectors. They have rank at most two. Their Dyson response is defined
for arbitrary complex currents, with the vacuum amplitude one at zero.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open SpatialSource ScatteringResponse MatrixOscillator HamiltonianDictionary

abbrev Pulse := SpatialSource.Source Address

def finiteZ (n : ℕ) := functional (cappedTime n) (scalarObs n) (vacuum (allowed n))
def interiorZ := functional time probe ground
def matrixZ (n : ℕ) [NeZero n] := functional (matrixFlow n) (matrixObs n) (empty n)

theorem inclusion_time {n : ℕ} (t : ℝ) (x : Capped n) :
    ((cappedTime n).U t x).val = time.U t x.val := rfl

variable {n : ℕ} [NeZero n]

theorem emission (J : Pulse) :
    toMatrix n (out (cappedTime n) (smear J (scalarObs n)) (vacuum (allowed n))) =
      out (matrixFlow n) (smear J (matrixObs n)) (empty n) := by
  rw [out_map J (scalarObs_cont n) (matrixObs_cont n) (toMatrix n) compare_time compare_probe,
    compare_vacuum]

theorem matched (J : Pulse) : finiteZ n J = matrixZ n J := by
  rw [finiteZ,matrixZ,← compare_vacuum]
  exact functional_map J (scalarObs_cont n) (matrixObs_cont n) (toMatrix n)
    compare_time compare_probe _

theorem calibrated (n : ℕ) [NeZero n] :
    finiteZ n (silent _) = 1 ∧ matrixZ n (silent _) = 1 ∧ interiorZ (silent _) = 1 := by
  rw [matched]
  have a := SpatialSource.normalized (matrixFlow n) (matrixObs n) (norm_empty n)
  exact ⟨a,a,SpatialSource.normalized time probe (BosonLevels.orthonormal.1 0)⟩

theorem packet_duality (n : ℕ) [NeZero n] :
    CyclicDictionary.Duality (vacuum (allowed n)) (empty n)
      (action (cappedTime n)) (action (matrixFlow n))
      (fun q => scalarObs n q) (fun q => matrixObs n q) (finiteZ n) (matrixZ n) :=
  ⟨toMatrix n,compare_vacuum n,compare_time,compare_probe,matched⟩

end
end Theory.KaluzaKlein
