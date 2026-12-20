import math.EventFlashGates
import math.EventFlashTest

/-!
# A joint realization of the finite and limiting tests

The emitting radius is 5/2 in the witness. The forecast itself
allows every emission radius strictly between 2 and 3 for this
exterior, every source phase and arbitrary in-plane rotations.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

def exampleFlash : Flash vacuum :=
  ⟨5/2,9,by norm_num [vacuum],by norm_num [vacuum],by norm_num [vacuum]⟩

theorem exact_numbers :
    exampleFlash.x = 81 ∧ exampleFlash.shadow = 3/13 ∧
    exampleFlash.orbit.vertical = 1/486 ∧
    exampleFlash.longer = √(2/3:ℝ)*(2*π/(√(1/27:ℝ)-1/27)) ∧
    exampleFlash.shorter = √(2/3:ℝ)*(2*π/(√(1/27:ℝ)+1/27)) := by
  have q : vacuum.Q exampleFlash.x = 2/3 := by
    norm_num [Exterior.Q,Flash.x,exampleFlash,vacuum]
  have a : vacuum.A exampleFlash.x = 1/729 := by
    norm_num [Flash.x,exampleFlash,vacuum]
  have b : vacuum.A vacuum.p = 1/27 := by norm_num [vacuum]
  have v : exampleFlash.ω = 1/27 := by rw [Flash.ω,a]; norm_num
  have w : exampleFlash.orbit.vertical = 1/486 := by
    rw [Flash.orbit,Site.vertical,vacuum.site_q]
    change vacuum.A exampleFlash.x/vacuum.Q exampleFlash.x = _
    rw [q,a]; norm_num
  have x : exampleFlash.x = 81 := by norm_num [Flash.x,exampleFlash]
  refine ⟨x,?_,w,?_,?_⟩
  · rw [Flash.shadow,b,a,q,x]; norm_num
  · rw [Flash.longer,b,v,Flash.clock,q]
  · rw [Flash.shorter,b,v,Flash.clock,q]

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
