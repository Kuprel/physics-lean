import math.PacketRank
import math.UnsolvedTargets

/-!
# Source comparison in the scalar transition model
-/
namespace PacketSourceChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.KaluzaKlein Theory.HamiltonianDictionary
open MatrixOscillator (matrixFlow empty)
open Filter Topology Set

def Models (a b : ℕ) :=
  UnsolvedTargets.duality (vacuum (allowed (a+2))) (empty (b+2))
    (action (cappedTime (a+2))) (action (matrixFlow (b+2)))
    (fun q => scalarObs (a+2) q) (fun q => matrixObs (b+2) q)
    (finiteZ (a+2)) (matrixZ (b+2))

theorem rank_criterion {S : Set Location} (hs : IsOpen S) (hne : S.Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    ∃ J : Pulse, tsupport J.val ⊆ S ∧ (∀ q, (J.val q).im = 0 ∧ ‖J.val q‖ < ε) ∧
      (∀ a b : ℕ, finiteZ (a+2) J = matrixZ (b+2) J ↔ Models a b) ∧
      ∀ b : ℕ, matrixZ (b+2) J ≠ interiorZ J := by
  obtain ⟨J,hj,hr,h,d⟩ := rank_test hs hne he
  refine ⟨J,hj,hr,fun a b => ⟨fun e => ?_,fun ⟨_,_,_,_,p⟩ => p J⟩,d⟩
  rw [matched] at e
  have m : a = b := h e
  subst b
  exact packet_duality _

example : ¬ Models 0 1 := by
  obtain ⟨J,_,_,h,_⟩ := rank_test isOpen_univ univ_nonempty one_pos
  rintro ⟨_,_,_,_,e⟩
  exact (by decide : (0:ℕ) ≠ 1) (h ((matched J).symm.trans (e J)))

example (J : Pulse) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, dist (matrixZ (n+2) J) (interiorZ J) < ε :=
  Metric.tendsto_nhds.mp (matrix_limit J) ε he

#print axioms packet_duality
#print axioms probe_at
#print axioms matrix_at
#print axioms outgoing_limit
#print axioms matrix_limit
#print axioms ScatteringResponse.loss
#print axioms strict_loss
#print axioms rank_criterion

end
end PacketSourceChecks
