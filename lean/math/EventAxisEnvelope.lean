import math.EventAxisLines

/-!
# Coordinates from neighboring receivers

The infimum of the crossings with outer stations is the squared
areal radius. Phase order selects the outer stations. Contacts
then supply samples of the normalized lapse. Denseness is a
property of the unknown configuration, not a supplied chart.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*}

def edge (P : I → Pairs) := sInf (range fun i => rim (P i))
def outside (P : I → Pairs) (i : I) :=
  {x : ℝ | ∃ j, tilt (P j) < tilt (P i) ∧ x = crossing (P i) (P j)}
def location (P : I → Pairs) (i : I) := sInf (outside P i)
def radius (P : I → Pairs) (i : I) := √(location P i)
def opening (P : I → Pairs) (i : I) := rim (P i)/location P i
def lapse (P : I → Pairs) (x : ℝ) :=
  limUnder (comap (location P) (𝓝 x)) (fun i => line (P i) (location P i))

structure Survey (P : I → Pairs) {G : Exterior} (U : Factor G) where
  flash : I → Flash G
  fits : ∀ i, Recorded (P i) U (flash i) 0
  dense : ∀ a b, G.p ≤ a → a < b → ∃ i, (flash i).x ∈ Ioo a b
  common : ∀ i j, (flash i).s = (flash j).s

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Pairs} (f : Survey P U)
include f

theorem ne : Nonempty I := by
  obtain ⟨i,_⟩ := f.dense G.p (G.p+1) le_rfl (by linarith)
  exact ⟨i⟩

theorem sampled {x : ℝ} (a : G.p ≤ x) {s : Set ℝ} (h : s ∈ 𝓝 x) :
    ∃ i, (f.flash i).x ∈ s := by
  obtain ⟨_,u,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨i,l⟩ := f.dense x u a m.2
  exact ⟨i,k ⟨m.1.trans l.1,l.2⟩⟩

theorem photon : edge P = G.p := by
  have := f.ne
  let T := range fun i => rim (P i)
  have b : G.p ∈ lowerBounds T := by
    rintro _ ⟨i,rfl⟩
    exact (f.fits i).bracket.1.le
  apply (show IsGLB T G.p from ?_).csInf_eq (range_nonempty _)
  refine ⟨b,?_⟩
  intro u k
  by_contra! m
  obtain ⟨i,j⟩ := f.dense _ _ le_rfl m
  exact (not_lt.mpr (show u ≤ rim (P i) from k (mem_range_self i)))
    ((f.fits i).bracket.2.trans j.2)

theorem locate (i : I) : location P i = (f.flash i).x := by
  have a := (f.flash i).above.le
  have l : (f.flash i).x ∈ lowerBounds (outside P i) := by
    rintro _ ⟨j,k,rfl⟩
    exact ((f.fits i).separate (f.fits j) k).1.le
  have d (x : ℝ) (b : (f.flash i).x < x) : ∃ y ∈ outside P i, y < x := by
    obtain ⟨j,k,m⟩ := f.dense _ _ a b
    have w := ((f.fits i).order (f.fits j)).mpr k
    exact ⟨_,⟨j,w,rfl⟩,(((f.fits i).separate (f.fits j) w).2.trans m)⟩
  obtain ⟨y,z,_⟩ := d _ (lt_add_of_pos_right _ one_pos)
  apply (show IsGLB (outside P i) (f.flash i).x from ?_).csInf_eq ⟨y,z⟩
  refine ⟨l,?_⟩
  intro x b
  by_contra! p
  obtain ⟨_,k,m⟩ := d x p
  exact (not_lt.mpr (b k)) m

theorem distance (i : I) : radius P i = (f.flash i).o := by
  rw [radius,f.locate,Flash.x,sqrt_sq (radial_pos ((f.flash i).inner.trans (f.flash i).span)).le]

theorem shadow (i : I) :
    Cap (U.receives (f.flash i).x (U.site (f.flash i) (f.fits i).small).rider) (opening P i) := by
  rw [opening,f.locate]
  exact (f.fits i).sky

theorem profile {x : ℝ} (a : G.p ≤ x) : lapse P x = G.F x / G.A G.p := by
  have : (comap (location P) (𝓝 x)).NeBot := by
    apply comap_neBot_iff.mpr
    intro s b
    obtain ⟨i,k⟩ := f.sampled a b
    exact ⟨i,by rw [f.locate]; exact k⟩
  have c := ((G.first x (G.hp.le.trans a)).continuousAt.tendsto.comp
    (tendsto_comap (f:=location P))).div_const (G.A G.p)
  apply Tendsto.limUnder_eq
  apply c.congr'
  filter_upwards with i
  rw [Function.comp_apply,f.locate,(f.fits i).normalized,G.contact]

theorem near {r : ℝ} (a : √G.p ≤ r) {s : Set ℝ} (b : s ∈ 𝓝 r) :
    ∃ i, radius P i ∈ s := by
  have z := (sqrt_pos.mpr G.p_pos).trans_le a
  have v := (pow_le_pow_left₀ (sqrt_nonneg G.p) a 2)
  rw [sq_sqrt G.p_pos.le] at v
  have c : Tendsto Real.sqrt (𝓝 (r^2)) (𝓝 (√(r^2))) := continuous_sqrt.tendsto _
  rw [sqrt_sq z.le] at c
  obtain ⟨i,k⟩ := f.sampled v (c b)
  exact ⟨i,by rw [radius,f.locate]; exact k⟩

end Survey
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
