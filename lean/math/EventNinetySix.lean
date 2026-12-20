import math.EventDensityAverage

/-!
# A finite shell measurement from two groups of 48 probabilities

Each group bounds the geometry at one end of a shell. The
prediction applies to all dominant-energy realizations of both
reports, even when the endpoint locations are not supplied.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology

variable {G : Exterior} {U : Factor G} {B C : Flash G}

def Reads (U : Factor G) (B : Flash G) (j : ℕ) (z : Evidence) :=
  ∃ A C, Consistent U A B C j z

def Available (U : Factor G) (B : Flash G) :=
  ∀ V ∈ 𝓝 (conclusion U B), ∀ᶠ j in atTop, ∃ (z : Evidence) (ε : ℝ),
    Reads U B j z ∧ 0 < ε ∧ ∀ t, dist t z < ε → controls V j t

theorem supply {I : Type*} {P : I → Pairs} (f : Survey P U)
    {q : Pairs} (b : Recorded q U B 0) (n : mono U) (s : ∀ i, (f.flash i).s = B.s)
    (e : share U B.s B.o < 1) : Available U B := by
  intro V h
  obtain ⟨i,l,g,u,r,t,m,o,x⟩ := robust f b n s e h
  filter_upwards [x] with j v
  obtain ⟨a,ε,w,c⟩ := v
  exact ⟨_,ε,⟨_,_,a⟩,w,fun y d => (c y d).2⟩

theorem available (n : U.Dominant) (e : share U B.s B.o < 1) : Available U B := by
  obtain ⟨P,f,s,_⟩ := AxisSurvey.available U B n B.x
  have b := records U B (U.allows n _) (d:=0) ⟨le_rfl,by positivity⟩
  exact supply f b (of_dominant n) s e

abbrev Reports := Evidence × Evidence

def Ends (U : Factor G) (B C : Flash G) (j : ℕ) (z : Reports) :=
  Reads U B j z.1 ∧ Reads U C j z.2

def Forces (W : Set (ℝ × ℝ)) (j : ℕ) (z : Reports) :=
  ∀ {G : Exterior} {U : Factor G} {B C : Flash G}, U.Dominant → Ends U B C j z →
    B.o < C.o ∧ (total U B C,average U B C) ∈ W ∧
    ∃ r ∈ Ioo B.o C.o, U.density r = average U B C

theorem ninety_six (n : U.Dominant) (a : Available U B) (b : Available U C) (e : B.o < C.o)
    {W : Set (ℝ × ℝ)} (h : W ∈ 𝓝 (total U B C,average U B C)) :
    ∀ᶠ j in atTop, ∃ (z : Reports) (ε : ℝ), Ends U B C j z ∧ 0 < ε ∧
      ∀ y : Reports, max (dist y.1 z.1) (dist y.2 z.2) < ε → Forces W j y := by
  obtain ⟨X,g,Y,m,v⟩ := surround n e h
  filter_upwards [a X g,b Y m] with j p q
  obtain ⟨l,r,k,u,t⟩ := p
  obtain ⟨w,s,c,x,o⟩ := q
  refine ⟨(l,w),min r s,⟨k,c⟩,lt_min u x,fun y z => ?_⟩
  rw [max_lt_iff] at z
  intro G' D L R d f
  obtain ⟨⟨_,_,k₁⟩,⟨_,_,k₂⟩⟩ := f
  obtain ⟨i,j⟩ := v _ (t y.1 (z.1.trans_le (min_le_left _ _)) k₁)
    _ (o y.2 (z.2.trans_le (min_le_right _ _)) k₂)
  rw [answer d] at j
  exact ⟨i,j,located d i⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
