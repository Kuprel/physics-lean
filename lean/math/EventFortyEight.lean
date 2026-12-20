import math.EventSpanOpen
import math.EventSpanChoose

/-!
# A finite interval test for both metric coefficients

Three frames contain 48 probabilities. Each frame contains four
pairs at one station and two pairs at each reference station.
The three central receivers must use a common source radius.
The comparison is uniform over all admissible second profiles
that obey the outward monotonicity condition.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

abbrev Evidence := Frame × Frame × Frame

def Consistent {G : Exterior} (U : Factor G) (A B C : Flash G) (j : ℕ) (z : Evidence) :=
  mono U ∧ A.s = B.s ∧ B.s = C.s ∧
    Models U A j z.1 ∧ Models U B j z.2.1 ∧ Models U C j z.2.2

def predicts (V : Set Result) (j : ℕ) (z : Evidence) :=
  ∃ (X Y Z : Set Point) (l u : ℝ), implies X j z.1 ∧ implies Y j z.2.1 ∧
    implies Z j z.2.2 ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ w ∈ Z,
      separates x y w l u ∧ ∀ v ∈ Ioo l u, output y v ∈ V

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {j : ℕ} {z : Evidence} {V : Set Result}

theorem sound (h : predicts V j z) (q : Consistent U A B C j z) : conclusion U B ∈ V := by
  obtain ⟨X,Y,Z,l,u,i,k,f,d⟩ := h
  obtain ⟨n,a,b,r,s,t⟩ := q
  obtain ⟨c,e⟩ := d _ (frame_sound r i) _ (frame_sound s k) _ (frame_sound t f)
  have v := e _ (squeeze n a b c)
  have w : output (point U B) (multiplier U B.o) = conclusion U B :=
    Prod.ext rfl (radial_value U B)
  rwa [← w]

theorem infer {I : Type*} {P : I → Pairs} (f : Survey P U)
    {q : Pairs} (b : Recorded q U B 0) (n : mono U) (s : ∀ i, (f.flash i).s = B.s)
    (e : share U B.s B.o < 1) (h : V ∈ 𝓝 (conclusion U B)) :
    ∃ i k i₁ i₂ a c k₁ k₂, ∀ᶠ j in atTop,
      let z : Evidence := (frame (P i₁) (P i₂) (f.fits i) j,
        frame (P a) (P c) b j,frame (P k₁) (P k₂) (f.fits k) j)
      Consistent U (f.flash i) B (f.flash k) j z ∧ predicts V j z := by
  obtain ⟨l,u,m,S,t,v⟩ := requested h
  obtain ⟨i,k,x,y,w⟩ := choose f n s e m
  have p : 0 < radius (point U (f.flash i)) :=
    (sqrt_pos.mpr G.p_pos).trans (f.flash i).outer
  obtain ⟨X,d,Y,g,Z,r,H⟩ := split_test p w t v
  obtain ⟨i₁,i₂,I₁⟩ := sixteen f (f.fits i) x d
  obtain ⟨a,c,I₂⟩ := sixteen f b (eligible b e) g
  obtain ⟨k₁,k₂,I₃⟩ := sixteen f (f.fits k) y r
  refine ⟨i,k,i₁,i₂,a,c,k₁,k₂,?_⟩
  filter_upwards [I₁,I₂,I₃] with j f₁ f₂ f₃
  exact ⟨⟨n,s i,(s k).symm,model (f.fits i₁) (f.fits i) (f.fits i₂) j,
      model (f.fits a) b (f.fits c) j,model (f.fits k₁) (f.fits k) (f.fits k₂) j⟩,
    ⟨X,Y,Z,l,u,f₁,f₂,f₃,H⟩⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
