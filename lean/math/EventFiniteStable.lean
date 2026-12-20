import math.EventFiniteProbabilities
import math.EventFiniteTarget

/-!
# Strict certificates persist in an open neighborhood of the twelve entries

For each target and each sufficiently late chosen gap there is a
positive error tolerance on the original probabilities. The required
tolerance can depend on every part of that choice.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology

variable {ι : Type*} {l : Filter ι} {a b c : ι → Bounds} {x y z : Bounds}
  {d : Box} {t : ℝ}

theorem Approaches.below_limit (h : Approaches l a x) (k : Approaches l b y)
    (e : below x y t) : ∀ᶠ i in l, below (a i) (b i) t := by
  have r := ((h.high.add_const t).mul k.top).eventually_lt
    ((k.low.add_const t).mul h.bottom) e.2
  exact r.mono fun _ v => ⟨e.1,v⟩

theorem accepts_limit (h : Approaches l a x) (k : Approaches l b y) (n : Approaches l c z)
    (v : d.accepts x y z) : ∀ᶠ i in l, d.accepts (a i) (b i) (c i) := by
  obtain ⟨e,f,g,⟨u,w,s,t⟩,⟨o,p⟩,q,r⟩ := v
  filter_upwards [h.bottom.eventually_const_lt e,k.bottom.eventually_const_lt f,
    n.bottom.eventually_const_lt g,h.high.eventually_lt k.low u,k.high.eventually_lt n.low w,
    h.below_limit k s,n.below_limit k t,k.low.eventually_const_lt o,k.low.eventually_lt_const p,
    k.bottom.eventually_const_lt q,k.top.eventually_lt_const r] with i A B C D E F G H I J K
  exact ⟨A,B,C,⟨D,E,F,G⟩,⟨H,I⟩,J,K⟩

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {p q r : Pairs} {j : ℕ}

theorem stable (h : Recorded p U A 0) (k : Recorded q U B 0) (n : Recorded r U C 0)
    (v : check d j (extract p q r j)) :
    ∀ᶠ z in 𝓝 (extract p q r j), check d j z := by
  have m : Tendsto id (𝓝 (extract p q r j)) (𝓝 (extract p q r j)) := tendsto_id
  have w := accepts_limit (reading_limit h j m.fst_nhds) (reading_limit k j m.snd_nhds.fst_nhds)
    (reading_limit n j m.snd_nhds.snd_nhds) v.2
  exact w.mono fun _ s => ⟨v.1,s⟩

theorem robust_twelve {I : Type*} {P : I → Pairs} (f : Survey P U)
    (b : Recorded q U B 0) {V : Set Triple} (h : V ∈ 𝓝 (result B)) :
    ∃ (i k : I) (d : Box), (∀ t ∈ d.region, display t ∈ V) ∧
      ∀ᶠ j in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ z : Data, dist z (extract (P i) q (P k) j) < ε → check d j z := by
  obtain ⟨i,k,g,w,z⟩ := twelve f b h
  refine ⟨i,k,g,w,?_⟩
  filter_upwards [z] with j v
  obtain ⟨ε,u,r⟩ := Metric.mem_nhds_iff.mp (stable (f.fits i) b (f.fits k) v)
  exact ⟨ε,u,fun _ s => r s⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
