import math.EventCubicExterior
import math.EventAreaAmbiguity

/-!
# A hidden range of areas behind an unchanged optical exterior

Positive horizon density suffices. The two interiors share every
clock history above the photon sphere, even at given radii,
and the full directional pass test for all observers there.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled Filter Topology

namespace Shared
variable {G H : Exterior} (e : Shared G H) {x : ℝ}

include e

theorem site (a : G.p < x) (b : H.p < x) : H.site x b = G.site x a := by
  obtain ⟨f,d,j⟩ := e.data x a.le
  simp [Exterior.site,f,d,j]

theorem history (a : G.p < x) (b : H.p < x) (Q : Mat) (t : ℝ) :
    Full.sample ((H.site x b).experiment Q) t =
    Full.sample ((G.site x a).experiment Q) t := by
  rw [e.site a b]

theorem sky (a : G.p < x) (O : Observer) : H.Pass x O = G.Pass x O := by
  have b : H.p < x := e.photon.trans_lt a
  funext d
  apply propext
  rw [H.pass_iff b,G.pass_iff a,e.photon,(e.data _ le_rfl).2.1,(e.data _ a.le).1]

variable {E : Type*} {P : E → Snapshot}

def copy (f : Fits P G) : Fits P H where
  x := f.x
  outer i := e.photon.trans_lt (f.outer i)
  good := f.good
  seen i := by rw [e.site (f.outer i)]; exact f.seen i

theorem unchanged (f : Fits P G) :
    (e.copy f).x = f.x ∧ (e.copy f).signal = f.signal ∧ (e.copy f).sees = f.sees ∧
    ((e.copy f).Dense ↔ f.Dense) := by
  refine ⟨rfl,?_,?_,?_⟩
  · funext i
    simp only [Fits.signal,copy,e.photon,(e.data _ le_rfl).2.1]
  · funext i
    simp only [Fits.sees,copy]
    rw [e.site (f.outer i)]
    exact e.sky (f.outer i) _
  · simp only [Fits.Dense,copy,e.photon]

end Shared

namespace Exterior
variable (G : Exterior)

def alternative (x : ℝ) :=
  ∃ H : Exterior, H.h = x ∧ H.Dominant ∧ Shared G H ∧
    (ContinuousOn G.J (Ici G.h) → ContinuousOn H.J (Ici H.h))

theorem hidden_interval (n : G.Dominant) (k : 0 < G.D G.h) {ε : ℝ} (e : 0 < ε) :
    ∃ l u : ℝ, l < u ∧ ∀ x ∈ Ioo l u, |x-G.h| < ε ∧ G.alternative x := by
  obtain ⟨s,d,c,h,t,a,w⟩ := Cubic.choose_join G k e
  obtain ⟨r,b,z⟩ := Cubic.initial_root h a w.self_of_nhds
  obtain ⟨l,u,mid,q⟩ := (Cubic.vary_root b z w).exists_Ioo_subset
  refine ⟨l,u,mid.1.trans mid.2,?_⟩
  intro x hx
  obtain ⟨v,m,y⟩ := q hx
  let j : Cubic.Join G := ⟨s,d,_,x,h,a.1,m,v,y⟩
  refine ⟨?_,j.model,rfl,j.dominant n,j.shared,j.smooth_join⟩
  rw [abs_lt]
  constructor <;> linarith only [t,a.1,a.2,v.1,v.2,h]

theorem different_area (n : G.Dominant) (k : 0 < G.D G.h) :
    ∃ H : Exterior, H.Dominant ∧ Shared G H ∧ H.area ≠ G.area ∧
      (ContinuousOn G.J (Ici G.h) → ContinuousOn H.J (Ici H.h)) := by
  obtain ⟨l,u,a,w⟩ := G.hidden_interval n k zero_lt_one
  obtain ⟨x,b,c⟩ := exists_between a
  obtain ⟨y,d,j⟩ := exists_between c
  have z : ∃ r ∈ Ioo l u, r ≠ G.h := by
    by_cases g : x = G.h
    · exact ⟨y,⟨b.trans d,j⟩,by rw [← g]; exact d.ne'⟩
    · exact ⟨x,⟨b,c⟩,g⟩
  obtain ⟨r,v,m⟩ := z
  obtain ⟨H,f,g,p,i⟩ := (w r v).2
  refine ⟨H,g,p,fun eq => m ?_,i⟩
  rw [← f]
  exact mul_left_cancel₀ (by positivity : 4*π ≠ 0) eq

end Exterior
end
end Theory.EventGeometry.Spherical
