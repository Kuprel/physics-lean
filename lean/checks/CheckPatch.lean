import math.DropletIdentification
import math.UnsolvedTargets

/-!
# Checks for recovery from local measurements in the oscillator models
-/
namespace PatchChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Droplet Theory.MatrixOscillator Theory.HamiltonianDictionary Theory.CyclicDictionary
open Filter Topology Set

theorem two_three {S : Set Place} (hs : IsOpen S) (hp : S.Nonempty) :
    ¬ ∃ U, Dictionary (matrixReading 2 ∘ ((↑) : S → Place))
      (particleReading 3 ∘ ((↑) : S → Place)) (empty 2) (filled 3) U := by
  obtain ⟨p,hp⟩ := hp
  rintro ⟨U,h⟩
  have k : closure (range ((↑) : S → Place)) ∈ 𝓝 p := by
    rw [Subtype.range_coe]
    exact mem_of_superset (hs.mem_nhds hp) subset_closure
  exact (by decide : (2:ℕ) ≠ 3) (same_rank_of_patch k h)

theorem test {S : Set Spacetime} (hs : IsOpen S) (hne : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Current, tsupport J.val ⊆ S ∧ (∀ q, (J.val q).im = 0 ∧ ‖J.val q‖ < ε) ∧
      ∀ a b : ℕ, matrixResponse (a+1) J = particleResponse (b+1) J ↔
        UnsolvedTargets.duality (empty (a+1)) (filled (b+1))
          (action (matrixFlow (a+1))) (action (particleFlow (b+1)))
          (matrixReading (a+1)) (particleReading (b+1))
          (matrixResponse (a+1)) (particleResponse (b+1)) := by
  obtain ⟨J,hj,hr,h⟩ := identification hs hne hε
  refine ⟨J,hj,hr,fun a b => ⟨fun eq => ?_,fun ⟨_,_,_,_,e⟩ => e J⟩⟩
  cases (h a b).mp eq
  exact droplet_duality _

example (J : Current) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, ‖matrixResponse (a+1) J - particleResponse (a+2) J‖ < ε := by
  obtain ⟨N,hN⟩ := resolution_limit J hε
  exact ⟨N,hN N le_rfl (N+1) (Nat.le_succ _)⟩

#print axioms Theory.SpatialSource.read_coefficients
#print axioms Theory.SpatialSource.recover_mean
#print axioms rank_iff
#print axioms bulk_total
#print axioms patch_total
#print axioms patch_iff
#print axioms local_signal
#print axioms identification
#print axioms resolution_limit
#print axioms two_three
#print axioms test

end
end PatchChecks
