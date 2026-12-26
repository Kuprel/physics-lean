import math.EventCubicFamily

/-!
# Replacing a neighbourhood of a non-vacuum horizon

Both metrics have the same photon radius and agree through their
second derivatives beyond the join. Even if continuity of the second
derivative on the exterior is required, the join preserves it.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Filter Topology

structure Shared (G H : Exterior) : Prop where
  photon : H.p = G.p
  data : ∀ x ≥ G.p, H.F x = G.F x ∧ H.A x = G.A x ∧ H.J x = G.J x

namespace Cubic

structure Join (G : Exterior) where
  s : ℝ
  d : ℝ
  c : ℝ
  r : ℝ
  positive : 0 < d
  above : G.h < s
  ready : feasible G s d c
  inside : r ∈ Ioo (s-2*d) s
  zero : leftF G s c r = 0

namespace Join
variable {G : Exterior} (z : Join G) {x : ℝ}

theorem delta : 2*z.d < z.s ∧ z.s < G.p :=
  have a := z.ready 0 ⟨le_rfl,mul_nonneg (by norm_num) z.positive.le⟩
  ⟨a.1,a.2.1⟩

theorem safe (u : z.r ≤ x) (b : x < z.s) :
    Safe z.s (G.F z.s) (G.A z.s) (G.J z.s) z.c (z.s-x) :=
  (z.ready (z.s-x) ⟨sub_nonneg.mpr b.le,by linarith only [u,z.inside.1]⟩).2.2.2

def model : Exterior where
  h := z.r
  p := G.p
  F := glue z.s (leftF G z.s z.c) G.F
  A := glue z.s (leftA G z.s z.c) G.A
  J := glue z.s (leftJ G z.s z.c) G.J
  hh := (sub_pos.mpr z.delta.1).trans z.inside.1
  hp := z.inside.2.trans z.delta.2
  horizon := by rw [glue,ite_eq_left z.inside.2,z.zero]
  photon := by rw [glue_right z.delta.2.le,glue_right z.delta.2.le,G.photon]
  first x _ := joinedF G z.s z.c z.above.le x
  second x _ := joinedA G z.s z.c z.above.le x
  rising x h := by
    rcases lt_or_ge x z.s with v|v
    · rw [glue,ite_eq_left v]; exact (z.safe h v).2.1
    · rw [glue_right v]; exact G.rising _ (z.above.le.trans v)
  falling x h := by
    rcases lt_or_ge x z.s with v|v
    · rw [glue,ite_eq_left v]; exact (z.safe h v).2.2.1
    · rw [glue_right v]; exact G.falling _ (z.above.le.trans v)
  bounded x h := by
    rcases lt_or_ge x z.s with v|v
    · rw [glue,ite_eq_left v]; exact (z.safe h v).1.le
    · rw [glue_right v]; exact G.bounded _ (z.above.le.trans v)

theorem beyond (a : z.s ≤ x) :
    z.model.F x = G.F x ∧ z.model.A x = G.A x ∧ z.model.J x = G.J x :=
  ⟨glue_right a,glue_right a,glue_right a⟩

theorem shared : Shared G z.model := ⟨rfl,fun _ h => z.beyond (z.delta.2.le.trans h)⟩

theorem energy (n : G.Dominant) (u : z.model.h ≤ x) :
    0 ≤ z.model.D x ∧ 0 ≤ z.model.D x + z.model.T x ∧ z.model.T x ≤ z.model.D x := by
  rcases lt_or_ge x z.s with v|v
  · have e := (z.safe u v).energy (n.1.2 _ z.above.le) (n.2 _ z.above.le) (sub_nonneg.mpr v.le)
    simp only [coeffD,coeffT,sub_sub_cancel] at e
    simpa only [Exterior.D,Exterior.T,model,glue,ite_eq_left v,leftF,leftA,leftJ] using e
  · have k := z.above.le.trans v
    obtain ⟨f,a,j⟩ := z.beyond v
    rw [Exterior.D,Exterior.T,f,a,j]
    exact ⟨n.1.1 x k,n.1.2 x k,n.2 x k⟩

theorem dominant (n : G.Dominant) : z.model.Dominant :=
  ⟨⟨fun _ h => (z.energy n h).1,fun _ h => (z.energy n h).2.1⟩,
    fun _ h => (z.energy n h).2.2⟩

theorem smooth_join (w : ContinuousOn G.J (Ici G.h)) :
    ContinuousOn z.model.J (Ici z.model.h) := by
  change ContinuousOn (glue z.s (leftJ G z.s z.c) G.J) (Ici z.r)
  rw [← Icc_union_Ici_eq_Ici z.inside.2.le]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Ici
  · have h : Continuous (leftJ G z.s z.c) := by unfold leftJ second; fun_prop
    exact h.continuousOn.congr (fun _ a => glue_left (matchJ G z.s z.c) a.2)
  · exact (w.mono (Ici_subset_Ici.mpr z.above.le)).congr (fun _ a => glue_right a)

end Join
end Cubic
end
end Theory.EventGeometry.Spherical
