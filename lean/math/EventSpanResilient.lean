import math.EventSpanMargin

/-!
# Stability of a finite station certificate

The radial input consists of two long gates in addition to
the geometry data. Perturb all sixteen probabilities independently
inside a neighborhood of the true frame.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

theorem resilient {I : Type*} {P : I → Pairs} {G : Exterior} {U : Factor G}
    (f : Survey P U) {F : Flash G} {p : Pairs} (b : Recorded p U F 0)
    (e : Eligible p F) {V : Set Point} (h : V ∈ 𝓝 (point U F)) :
    ∃ i k, ∀ᶠ j in atTop, ∀ᶠ z in 𝓝 (frame (P i) (P k) b j), implies V j z := by
  obtain ⟨R,x,W,y,H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨i,k,d,w,q⟩ := twelve f b x
  obtain ⟨l,u,v,c⟩ := mem_nhds_iff_exists_Ioo_subset.mp y
  obtain ⟨t,g⟩ := margin b e v
  refine ⟨i,k,?_⟩
  filter_upwards [q,g] with j a m
  have r := Sparse.stable (f.fits i) b (f.fits k) a
  have s := persists (exists_gates b j) m
  have idT : Tendsto id (𝓝 (frame (P i) (P k) b j)) (𝓝 (frame (P i) (P k) b j)) := tendsto_id
  have mid : Tendsto middle (𝓝 (frame (P i) (P k) b j)) (𝓝 (actual b j)) :=
    idT.fst_nhds.snd_nhds.fst_nhds.prodMk_nhds idT.snd_nhds
  filter_upwards [idT.fst_nhds.eventually r,mid.eventually s] with z p q
  obtain ⟨m,n⟩ := clear_imp q
  refine ⟨d,t,p,m,?_⟩
  rintro ⟨a,b⟩ ⟨⟨u,k,rfl⟩,g⟩
  exact H ⟨w u k,c (n g)⟩

theorem stable_triple {X Y Z : Set Point} {l u : ℝ} {V : Set Result} {j : ℕ}
    {a b c : Frame}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ w ∈ Z,
      separates x y w l u ∧ ∀ v ∈ Ioo l u, output y v ∈ V)
    (x : ∀ᶠ i in 𝓝 a, implies X j i) (y : ∀ᶠ i in 𝓝 b, implies Y j i)
    (z : ∀ᶠ i in 𝓝 c, implies Z j i) :
    ∀ᶠ i in 𝓝 (a,b,c), Span.predicts V j i := by
  have m : Tendsto id (𝓝 (a,b,c)) (𝓝 (a,b,c)) := tendsto_id
  filter_upwards [m.fst_nhds.eventually x,m.snd_nhds.fst_nhds.eventually y,
    m.snd_nhds.snd_nhds.eventually z] with i r s t using ⟨X,Y,Z,l,u,r,s,t,h⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
