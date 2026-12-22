import math.EventNormalInference
import physics.EventNormalCrossing
import physics.EventSurveyDecision

/-!
# Two raw probabilities predict an angular threshold

Two complete reference clocks force the vacuum law. The additional
laboratory supplies two numbers on an axis perpendicular to its orbit.
It need not supply a full table or pass the transfer invertibility test.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution Coupled

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
  {i j : E} {x t : ℝ} {Q : Mat}
include f in
theorem normal_prediction (n : G.Dominant)
    (a : Pair (P i) (1/216) (1/2)) (b : Pair (P j) (1/1728) (3/4))
    (u : G.p < x) (o : Normal.Aligned Q)
    (c : Normal.zero (Full.sample ((G.site x u).experiment Q) t) = Normal.common)
    (e : Normal.shift (Full.sample ((G.site x u).experiment Q) t) = Normal.common) :
    Normal.target (Full.sample ((G.site x u).experiment Q) t) = Normal.reserve ∧
    x = 81 ∧ G.Q x = 2/3 ∧ G.A x = 1/729 ∧
    Cap (G.Pass x (G.site x u).rider) (3/13) ∧
    AngularRange (G.Pass x (G.site x u).rider) 28.70 28.72 := by
  obtain ⟨v,_,k⟩ := Normal.exact_pair (Normal.law _ o t) c e
  have l : G.h = 4 := by
    have m := f.example_area n a.1 a.2 b.1 b.2
    rw [Exterior.area,show 16*π = 4*π*4 by ring] at m
    exact mul_left_cancel₀ (by positivity : 4*π ≠ 0) m
  have d : G.D G.h = 0 := by
    have y : G.h = G.upper (f.x i) := by
      rw [← f.size_eq,l,size,a.1,a.2]
      norm_num [areaLimit]
    exact G.zero_inside n ((G.saturates n (f.outer i)).mp y) le_rfl (f.inside i)
  obtain ⟨w,q,r,g⟩ := G.normal_orbit n l d u v
  refine ⟨k,w,q,r,g,?_⟩
  obtain ⟨z,α,p,s,y⟩ := g
  exact ⟨z,α,p,y,Normal.angle p s⟩

end Fits

theorem normal_realized :
    ∃ t > 0, ∀ Q, Normal.Aligned Q →
      let p := Full.sample ((vacuum.site 81 (by norm_num [vacuum])).experiment Q) t
      Normal.zero p = Normal.common ∧ Normal.shift p = Normal.common ∧
      Normal.target p = Normal.reserve := by
  apply Normal.possible
  rw [Site.vertical,vacuum.site_q]
  norm_num [Exterior.site,Exterior.Q,vacuum]

end
end Theory.EventGeometry.Spherical
