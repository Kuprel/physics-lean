import math.EventFiniteStable

/-!
# Uniformity over alternative physical realizations

A calibrated subject may be absent from the dense reference
catalogue. Once two reference stations and a gap index are
selected, the datum consists of twelve real numbers. A positive
tolerance on those entries suffices to constrain every other
realization, including ones with different source radii.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology

def Realizes {G : Exterior} (U : Factor G) (A B C : Flash G) (j : ℕ) (z : Data) : Prop :=
  ∃ p q r, Recorded p U A 0 ∧ Recorded q U B 0 ∧ Recorded r U C 0 ∧
    z = extract p q r j

def predicts (V : Set Triple) (j : ℕ) (z : Data) : Prop :=
  ∀ {G : Exterior} {U : Factor G} {A B C : Flash G}, Realizes U A B C j z →
    A.x < B.x ∧ B.x < C.x ∧ result B ∈ V

theorem of_check {V : Set Triple} {d : Box} {j : ℕ} {z : Data}
    (u : ∀ t ∈ d.region, display t ∈ V) (e : check d j z) : predicts V j z := by
  rintro G U A B C ⟨p,q,r,h,k,m,rfl⟩
  exact all_models u h k m e

theorem finite_prediction {G : Exterior} {U : Factor G} {B : Flash G} {q : Pairs}
    {I : Type*} {P : I → Pairs} (f : Survey P U)
    (b : Recorded q U B 0) {V : Set Triple} (h : V ∈ 𝓝 (result B)) :
    ∃ (i k : I) (d : Box), (∀ t ∈ d.region, display t ∈ V) ∧
      ∀ᶠ j in atTop, ∃ (z : Data) (ε : ℝ), 0 < ε ∧ z = extract (P i) q (P k) j ∧
        Realizes U (f.flash i) B (f.flash k) j z ∧
        ∀ y : Data, dist y z < ε → check d j y ∧ predicts V j y := by
  obtain ⟨i,k,d,w,p⟩ := robust_twelve f b h
  refine ⟨i,k,d,w,?_⟩
  filter_upwards [p] with j v
  obtain ⟨ε,e,s⟩ := v
  exact ⟨_,ε,e,rfl,⟨P i,q,P k,f.fits i,b,f.fits k,rfl⟩,
    fun y r => ⟨s y r,of_check w (s y r)⟩⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
