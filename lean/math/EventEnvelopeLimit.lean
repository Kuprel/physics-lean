import math.EventEnvelope

/-!
# The profile and the photon sphere as extrema of observed quantities

All infima and suprema below are over untimed tables or values
recovered from them. No assignment of radii enters the estimators.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Orbital Filter Topology

variable {E : Type*}

def envelope (P : E → Snapshot) (x : ℝ) :=
  sInf (range fun i => intercept (P i) + x*slope (P i))
def peak (P : E → Snapshot) := sSup (range fun i => slope (P i))
def photonSq (P : E → Snapshot) := sInf (range (radiusSq P))

namespace Fits
variable {P : E → Snapshot} {G : Exterior} (f : Fits P G) (d : f.Dense)
include d

theorem ne : Nonempty E := by
  obtain ⟨i,_⟩ := d G.p (G.p+1) le_rfl (by linarith)
  exact ⟨i⟩

theorem hits {x : ℝ} (a : G.p ≤ x) {s : Set ℝ} (h : s ∈ 𝓝 x) :
    ∃ i, f.x i ∈ s := by
  obtain ⟨_,u,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨i,l⟩ := d x u a m.2
  exact ⟨i,k ⟨m.1.trans l.1,l.2⟩⟩

theorem photon : photonSq P = G.p := by
  have := f.ne d
  change sInf (range (radiusSq P)) = _
  apply le_antisymm
  · by_contra! k
    obtain ⟨i,b⟩ := d _ _ le_rfl k
    have g : BddBelow (range (radiusSq P)) :=
      ⟨G.p,by rintro _ ⟨j,rfl⟩; rw [f.location d]; exact (f.outer j).le⟩
    have u := csInf_le g (mem_range_self i)
    rw [f.location d] at u
    exact (not_le.mpr b.2) u
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    rw [f.location d]
    exact (f.outer _).le

theorem barrier : peak P = G.A G.p := by
  have := f.ne d
  let T := range fun i => slope (P i)
  have a : G.A G.p ∈ upperBounds T := by
    rintro _ ⟨i,rfl⟩
    change slope (P i) ≤ G.A G.p
    rw [f.slope_eq]
    exact (G.anti G.hp.le (f.inside i) (f.outer i)).le
  apply (show IsLUB T (G.A G.p) from ?_).csSup_eq (range_nonempty _)
  refine ⟨a,?_⟩
  intro b h
  by_contra! k
  have t := (G.second _ G.hp.le).continuousAt.eventually (lt_mem_nhds k)
  obtain ⟨i,e⟩ := f.hits d le_rfl t
  have l : slope (P i) ≤ b := h (mem_range_self i)
  rw [f.slope_eq] at l
  exact (not_lt.mpr l) e

theorem profile {x : ℝ} (hx : G.p ≤ x) : envelope P x = G.F x := by
  have := f.ne d
  let T := range fun i => intercept (P i) + x*slope (P i)
  have a : G.F x ∈ lowerBounds T := by
    rintro _ ⟨i,rfl⟩
    change G.F x ≤ intercept (P i) + x*slope (P i)
    rw [f.slope_eq,f.intercept_eq]
    exact G.support (f.inside i) (G.hp.le.trans hx)
  apply (show IsGLB T (G.F x) from ?_).csInf_eq (range_nonempty _)
  refine ⟨a,?_⟩
  intro b h
  by_contra! k
  have w := G.hp.le.trans hx
  have m := (G.second x w).continuousAt
  have t : ContinuousAt (fun y => G.line y x) x :=
    ((G.first x w).continuousAt.sub (continuousAt_id.mul m)).add
      (continuousAt_const.mul m)
  have u := t.eventually (gt_mem_nhds (show G.line x x < b by rwa [G.contact]))
  obtain ⟨i,e⟩ := f.hits d hx u
  have l : b ≤ intercept (P i) + x*slope (P i) := h (mem_range_self i)
  rw [f.slope_eq,f.intercept_eq] at l
  exact (not_lt.mpr l) e

theorem unique {H : Exterior} (g : Fits P H) (e : g.Dense) :
    f.x = g.x ∧ G.p = H.p ∧ EqOn G.F H.F (Ici G.p) := by
  have k := (f.photon d).symm.trans (g.photon e)
  refine ⟨funext (fun i => (f.location d i).symm.trans (g.location e i)),k,?_⟩
  intro x hx
  exact (f.profile d hx).symm.trans (g.profile e (k ▸ hx))

end Fits
end
end Theory.EventGeometry.Spherical
