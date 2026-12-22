import math.EventFlashExample
import physics.EventFlashGates
import physics.EventFlashTest

/-!
# A joint realization of the finite and limiting tests

The emitting radius is 5/2 in the witness. The forecast itself
allows every emission radius strictly between 2 and 3 for this
exterior, every source phase and arbitrary in-plane rotations.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

theorem joint_realization :
    ∃ (E : Type) (P : E → Snapshot) (_ : Fits P vacuum) (i j : E)
      (a : Reading Forty.first.mid) (b : Reading Forty.second.mid) (t : ℝ),
      0 < a.ε ∧ 0 < b.ε ∧ a.Matches (P i) ∧ b.Matches (P j) ∧
      0 < t ∧ Normal.zero (Full.sample (exampleFlash.orbit.experiment 1) t) = Normal.common ∧
      Normal.shift (Full.sample (exampleFlash.orbit.experiment 1) t) = Normal.common ∧
      ∀ d ∈ Icc 0 (2*π), exampleFlash.Forecast d ∧
        ∀ B, Normal.Aligned B → exampleFlash.Predictions B d := by
  obtain ⟨E,P,f,i,j,_,a,b,_,_,_,_,_,u,v,g,h⟩ := three_realized
  obtain ⟨t,k,w⟩ := Normal.possible exampleFlash.orbit exact_numbers.2.2.1
  obtain ⟨x,y,_⟩ := w _ Normal.aligned_one
  have z : Normal.Close Normal.common := by norm_num [Normal.Close]
  have l := x.symm ▸ z
  have m := y.symm ▸ z
  exact ⟨E,P,f,i,j,a,b,t,u,v,g,h,k,x,y,fun _ p =>
    ⟨exampleFlash.from_tables f vacuum_dominant g h Normal.aligned_one l m p,
    fun _ j => exampleFlash.quantum_from_tables f vacuum_dominant g h Normal.aligned_one l m p j⟩⟩

end
end Theory.EventGeometry.Spherical.Optics
