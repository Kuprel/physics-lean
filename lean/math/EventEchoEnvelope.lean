import math.EventEchoTangent

/-!
# Pinning down orbits without a clock, an image or radial labels

The measured weight may vary with radius. Dividing each
observed line by its own weight gives supporting lines of one
function with a common time normalization. The photon sphere and
all orbit radii can be read from this family.
-/
namespace Theory.EventGeometry.Spherical.Radial.Echo
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*}

def edge (P : I → Tables) := sInf (range fun i => rim (P i))
def lapse (P : I → Tables) (x : ℝ) := sInf (range fun i => line (P i) x)
def touches (P : I → Tables) (i : I) :=
  {x : ℝ | edge P ≤ x ∧ lapse P x = line (P i) x}
def location (P : I → Tables) (i : I) := sInf (touches P i)
def radius (P : I → Tables) (i : I) := √(location P i)
def opening (P : I → Tables) (i : I) := rim (P i)/location P i

structure Survey (P : I → Tables) {G : Exterior} (U : Factor G) where
  flash : I → Flash G
  fits : ∀ i, Observed (P i) U (flash i)
  dense : ∀ a b, G.p ≤ a → a < b → ∃ i, (flash i).x ∈ Ioo a b

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Tables} (f : Survey P U)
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

theorem profile {x : ℝ} (a : G.p ≤ x) : lapse P x = G.F x / G.A G.p := by
  have := f.ne
  let T := range fun i => line (P i) x
  have p := G.rising _ G.hp.le
  have w := G.hp.le.trans a
  have l : G.F x / G.A G.p ∈ lowerBounds T := by
    rintro _ ⟨i,rfl⟩
    change G.F x / G.A G.p ≤ line (P i) x
    rw [(f.fits i).normalized]
    exact div_le_div_of_nonneg_right (G.support (G.hp.trans (f.flash i).above).le w) p.le
  apply (show IsGLB T (G.F x / G.A G.p) from ?_).csInf_eq (range_nonempty _)
  refine ⟨l,?_⟩
  intro u k
  by_contra! m
  have n := (G.second x w).continuousAt
  have t : ContinuousAt (fun y => G.line y x / G.A G.p) x :=
    (((G.first x w).continuousAt.sub (continuousAt_id.mul n)).add
      (continuousAt_const.mul n)).div_const _
  have r := t.eventually (gt_mem_nhds (show G.line x x / G.A G.p < u by rwa [G.contact]))
  obtain ⟨i,e⟩ := f.sampled a r
  have v : u ≤ line (P i) x := k (mem_range_self i)
  rw [(f.fits i).normalized] at v
  exact (not_lt.mpr v) e

theorem contact (i : I) : touches P i = {(f.flash i).x} := by
  ext x
  rw [touches,mem_ofPred_eq,mem_singleton_iff,f.photon]
  have k := (f.flash i).above
  constructor
  · rintro ⟨a,e⟩
    rw [f.profile a,(f.fits i).normalized] at e
    have v := (div_left_inj' (G.rising _ G.hp.le).ne').mp e
    rcases lt_trichotomy x (f.flash i).x with b|b|b
    · exact False.elim ((G.strict_support (G.hp.le.trans a) b).2.ne v)
    · exact b
    · exact False.elim ((G.strict_support (G.hp.trans k).le b).1.ne v)
  · rintro rfl
    rw [f.profile k.le,(f.fits i).normalized,G.contact]
    exact ⟨k.le,rfl⟩

theorem locate (i : I) : location P i = (f.flash i).x := by
  rw [location,f.contact,csInf_singleton]

theorem distance (i : I) : radius P i = (f.flash i).o := by
  rw [radius,f.locate,Flash.x,sqrt_sq (radial_pos ((f.flash i).inner.trans (f.flash i).span)).le]

theorem shadow (i : I) :
    Cap (U.receives (f.flash i).x (U.site (f.flash i) (f.fits i).small).rider) (opening P i) := by
  rw [opening,f.locate]; exact (f.fits i).sky

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Echo
