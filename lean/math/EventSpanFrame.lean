import math.EventSpanPacket

/-!
# Sixteen probability entries place a station in an open set

The central station supplies four pairs. Two reference stations
supply two pairs each. The output now includes the critical
phase deficit in addition to the three geometric quantities.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

abbrev Point := Sparse.Triple × ℝ
abbrev Frame := Sparse.Data × Extra
variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def point (U : Factor G) (F : Flash G) : Point := (result F,missing U F)
def middle (z : Frame) : Local := (z.1.2.1,z.2)
def frame (p r : Pairs) {q : Pairs} (h : Recorded q U F 0) (j : ℕ) : Frame :=
  (extract p q r j,longRead U F h.small j)

def Models (U : Factor G) (F : Flash G) (j : ℕ) (z : Frame) :=
  ∃ (A C : Flash G) (p q r : Pairs), Recorded p U A 0 ∧ Tracks U F q z.2 j ∧
    Recorded r U C 0 ∧ z.1 = extract p q r j

def implies (V : Set Point) (j : ℕ) (z : Frame) :=
  ∃ (d : Box) (t : ℝ), check d j z.1 ∧ permits (middle z) j t ∧
    (display '' d.region) ×ˢ range (middle z) j t ⊆ V

theorem model {q r : Pairs} {A C : Flash G}
    (a : Recorded p U A 0) (b : Recorded q U F 0) (c : Recorded r U C 0) (j : ℕ) :
    Models U F j (frame p r b j) := ⟨_,_,p,q,r,a,exists_gates b j,c,rfl⟩

theorem frame_sound {V : Set Point} {j : ℕ} {z : Frame}
    (m : Models U F j z) (h : implies V j z) : point U F ∈ V := by
  obtain ⟨A,C,p,q,r,l,b,u,w⟩ := m
  obtain ⟨d,t,a,e,k⟩ := h
  have eq : middle z = packet q z.2 j := by rw [middle,w]; rfl
  rw [eq] at e k
  rw [w] at a
  have n := sound l b.1 u a
  exact k ⟨⟨state F,n.2.2,exact_result F⟩,angle b e⟩

theorem sixteen {I : Type*} {P : I → Pairs} (f : Survey P U)
    (b : Recorded p U F 0) (e : Eligible p F) {V : Set Point} (h : V ∈ 𝓝 (point U F)) :
    ∃ i k, ∀ᶠ j in atTop, implies V j (frame (P i) (P k) b j) := by
  obtain ⟨R,x,W,y,k⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨i,l,d,v,w⟩ := twelve f b x
  obtain ⟨t,r⟩ := fits b e W y
  refine ⟨i,l,?_⟩
  filter_upwards [w,r] with j a m
  refine ⟨d,t,a,m.1,?_⟩
  rintro ⟨o,g⟩ ⟨⟨u,c,rfl⟩,l⟩
  exact k ⟨v u c,m.2 l⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
