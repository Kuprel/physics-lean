import math.EventOrbitReplica
import math.EventAreaCriterion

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

theorem Site.replica (U : Site) (b : U.balanced) :
    ∃ (H : Exterior) (x : ℝ) (a : H.p < x),
      H.Dominant ∧ 0 < H.D H.h ∧ Tendsto H.F atTop (𝓝 1) ∧
      ∀ Q, U.experiment Q = (H.site x a).experiment Q := by
  obtain ⟨m,q,r,t⟩ := Parameters.build U.positive U.hsmall U.ha
  have w := U.positive.trans_eq q.symm
  have z : ((m.model w).site m.s (m.outer w)).q = U.q := by
    rw [(m.model w).site_q,(m.lab w).2.2.1,q]
  exact ⟨m.model w,m.s,m.outer w,m.dominant w,(m.strict w le_rfl).1,m.normalized w,
    fun Q => Site.identical b (m.balanced w t) ((m.lab w).2.1.trans r).symm z.symm Q⟩

namespace Fits
variable (f : Fits P G)

/-- The corresponding clock experiments agree as functions of orientation and time. -/
def SameClocks {H : Exterior} (g : Fits P H) :=
  ∀ i Q, (G.site (f.x i) (f.outer i)).experiment Q = (H.site (g.x i) (g.outer i)).experiment Q

theorem SameClocks.all_times {f : Fits P G} {H : Exterior} {g : Fits P H}
    (h : f.SameClocks g) (i : E) (Q : Mat) (t : ℝ) :
    Full.sample ((G.site (f.x i) (f.outer i)).experiment Q) t =
    Full.sample ((H.site (g.x i) (g.outer i)).experiment Q) t := by rw [h i Q]

end Fits
end
end Theory.EventGeometry.Spherical
