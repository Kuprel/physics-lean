import math.EventSingleOrbit
import physics.EventThirdClock

/-!
# No single orbit suffices, even with the entire clock history

In the vacuum case the replica changes the hidden radius of the
experiment. Once a positive-density fit exists the inner replacement
can vary the horizon while leaving the replica's outer profile fixed.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set Filter Topology JacobiEvolution.Coupled

variable {E : Type*} {P : E → Snapshot} {G : Exterior}

namespace Fits
variable (f : Fits P G)

theorem single (n : G.Dominant) (a : ∀ i j, slope (P i) = slope (P j)) :
    ∃ (H : Exterior) (g : Fits P H), H.Dominant ∧ 0 < H.D H.h ∧ f.SameClocks g := by
  rcases (n.1.1 _ le_rfl).eq_or_lt with e|d
  · cases isEmpty_or_nonempty E with
    | inl empty =>
      let g : Fits P Twin.model := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,
        f.good,fun i => isEmptyElim i⟩
      exact ⟨_,g,Twin.dominant,(Twin.inequalities le_rfl).1,fun i => isEmptyElim i⟩
    | inr has =>
      obtain ⟨i⟩ := has
      have u (k : E) : f.x k = f.x i := by
        apply G.anti.injOn (f.inside k) (f.inside i)
        rw [← f.slope_eq,← f.slope_eq,a k i]
      obtain ⟨H,y,b,h,z,_,v⟩ := Site.replica _ (G.vacuum_balance n e.symm (f.outer i))
      have m (k : E) (Q : Mat) :
          (G.site (f.x k) (f.outer k)).experiment Q = (H.site y b).experiment Q := by
        simpa only [u k] using v Q
      let g : Fits P H := {
        x := fun _ => y
        outer := fun _ => b
        good := f.good
        seen := by
          intro k
          obtain ⟨t,Q,o,w⟩ := f.seen k
          exact ⟨t,Q,o,w.trans (by rw [m])⟩ }
      exact ⟨H,g,h,z,m⟩
  · exact ⟨G,f,n,d,fun _ _ => rfl⟩

end Fits
end
end Theory.EventGeometry.Spherical
