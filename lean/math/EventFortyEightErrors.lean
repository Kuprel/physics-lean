import math.EventSpanResilient
import math.EventSpanHalo
import math.EventFiniteNoise

/-!
# Forty-eight comparisons at finite precision

The input is three groups of three receivers. For any open
target on the four recovered quantities, the reference locations
can be fixed before choosing a sufficiently late gap. The
resulting forty-eight probabilities admit a positive simultaneous
tolerance. All alternative realizations within it meet the target.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

def controls (V : Set Result) (j : ℕ) (z : Evidence) :=
  ∀ {G : Exterior} {U : Factor G} {A B C : Flash G},
    Consistent U A B C j z → conclusion U B ∈ V

variable {G : Exterior} {U : Factor G} {B : Flash G} {V : Set Result}

theorem robust {I : Type*} {P : I → Pairs} (f : Survey P U)
    {q : Pairs} (b : Recorded q U B 0) (n : mono U) (s : ∀ i, (f.flash i).s = B.s)
    (e : share U B.s B.o < 1) (h : V ∈ 𝓝 (conclusion U B)) :
    ∃ i k i₁ i₂ a c k₁ k₂, ∀ᶠ j in atTop,
      let z : Evidence := (frame (P i₁) (P i₂) (f.fits i) j,
        frame (P a) (P c) b j,frame (P k₁) (P k₂) (f.fits k) j)
      Consistent U (f.flash i) B (f.flash k) j z ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y z < ε → predicts V j y ∧ controls V j y := by
  obtain ⟨l,u,m,S,t,v⟩ := requested h
  obtain ⟨i,k,x,y,w⟩ := choose f n s e m
  have p : 0 < radius (point U (f.flash i)) :=
    (sqrt_pos.mpr G.p_pos).trans (f.flash i).outer
  obtain ⟨X,d,Y,g,Z,r,H⟩ := split_test p w t v
  obtain ⟨i₁,i₂,I₁⟩ := resilient f (f.fits i) x d
  obtain ⟨a,c,I₂⟩ := resilient f b (eligible b e) g
  obtain ⟨k₁,k₂,I₃⟩ := resilient f (f.fits k) y r
  refine ⟨i,k,i₁,i₂,a,c,k₁,k₂,?_⟩
  filter_upwards [I₁,I₂,I₃] with j f₁ f₂ f₃
  obtain ⟨ε,z,R⟩ := Metric.mem_nhds_iff.mp (stable_triple H f₁ f₂ f₃)
  refine ⟨⟨n,s i,(s k).symm,model (f.fits i₁) (f.fits i) (f.fits i₂) j,
      model (f.fits a) b (f.fits c) j,model (f.fits k₁) (f.fits k) (f.fits k₂) j⟩,
    ε,z,fun t q => ⟨R q,?_⟩⟩
  intro G' U' L D R' K
  exact sound (R q) K

theorem halo (v : V ∈ 𝓝 ((20,160,1/3),401/640)) :
    ∀ᶠ j in atTop, ∃ (A C : Flash Halo.model) (z : Evidence) (ε : ℝ),
      Consistent Halo.factor A Halo.pulse C j z ∧
      0 < ε ∧ ∀ y, dist y z < ε → controls V j y := by
  obtain ⟨P,f,s,_⟩ := halo_survey
  rw [← halo_answer] at v
  have b := records Halo.factor Halo.pulse (Halo.factor.allows Halo.dominant _)
    (d:=0) ⟨le_rfl,by positivity⟩
  obtain ⟨i,k,g,u,r,t,m,n,h⟩ := robust f b (of_dominant Halo.dominant) s halo_share v
  filter_upwards [h] with j k
  obtain ⟨a,ε,w,c⟩ := k
  exact ⟨_,_,_,ε,a,w,fun y d => (c y d).2⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
