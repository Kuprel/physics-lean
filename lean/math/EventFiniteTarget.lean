import math.EventFiniteBox

/-!
# Arbitrary target precision with only twelve selected probabilities

Given a dense family of possible receiver locations, choose
neighbors of the subject sufficiently close on each side. For
every sufficiently late choice of a second gap, an explicit
finite check then confines the radius, normalized time coefficient
and squared sine of the shadow radius to the requested open set.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology Metric

variable {G : Exterior} {U : Factor G} {F : Flash G} {V : Set Triple}

theorem neighborhood (h : V ∈ 𝓝 (result F)) :
    ∃ d : Box, 0 < d.xl ∧ state F ∈ d.region ∧ ∀ t ∈ d.region, display t ∈ V := by
  rw [← exact_result F] at h
  obtain ⟨r,p,q⟩ := Metric.mem_nhds_iff.mp ((display_cont F).preimage_mem_nhds h)
  have k := G.p_pos.trans F.above
  let d : Box := ⟨G.label F.x-r,G.label F.x+r,max (F.x/2) (F.x-r),F.x+r,power F-r,power F+r⟩
  refine ⟨d,lt_of_lt_of_le (half_pos k) (le_max_left _ _),?_,?_⟩
  · exact ⟨⟨sub_lt_self _ p,lt_add_of_pos_right _ p⟩,
      ⟨max_lt (half_lt_self k) (sub_lt_self _ p),lt_add_of_pos_right _ p⟩,
      sub_lt_self _ p,lt_add_of_pos_right _ p⟩
  · rintro ⟨z,x,v⟩ ⟨⟨a,b⟩,⟨m,n⟩,c,e⟩
    apply q
    simp only [Metric.mem_ball,state,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    dsimp only [d] at a b m n c e
    exact ⟨⟨by linarith only [a],by linarith only [b]⟩,
      ⟨by linarith only [(max_lt_iff.mp m).2],by linarith only [n]⟩,
      by linarith only [c],by linarith only [e]⟩

theorem all_models {p q r : Pairs} {A B C : Flash G} {j : ℕ} {d : Box}
    (e : ∀ t ∈ d.region, display t ∈ V)
    (a : Recorded p U A 0) (b : Recorded q U B 0) (c : Recorded r U C 0)
    (k : check d j (extract p q r j)) :
    A.x < B.x ∧ B.x < C.x ∧ result B ∈ V := by
  obtain ⟨s,t,f⟩ := sound a b c k
  exact ⟨s,t,by rw [← exact_result B]; exact e _ f⟩

theorem twelve {I : Type*} {P : I → Pairs} (f : Survey P U)
    {q : Pairs} (b : Recorded q U F 0) (h : V ∈ 𝓝 (result F)) :
    ∃ (i k : I) (d : Box), (∀ t ∈ d.region, display t ∈ V) ∧
      ∀ᶠ j in atTop, check d j (extract (P i) q (P k) j) := by
  obtain ⟨d,u,w,z⟩ := neighborhood h
  have a : d.xl < F.x := w.2.1.1
  have v : F.x < d.xh := w.2.1.2
  obtain ⟨i,x⟩ := f.dense _ _ (le_max_left G.p d.xl) (max_lt F.above a)
  obtain ⟨k,y⟩ := f.dense _ _ F.above.le v
  exact ⟨i,k,d,z,sufficient (f.fits i) b (f.fits k) w u
    ⟨(max_lt_iff.mp x.1).2,x.2⟩ y⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
