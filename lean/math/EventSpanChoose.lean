import math.EventSpanSqueeze
import math.EventSpanBranch

/-!
# Choosing two nearby stations

One strict eligibility condition at the target propagates to
both neighbors. Neither of the chosen radii nor their distances
from the subject has to be supplied in the finite data.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

variable {I : Type*} {P : I → Pairs} {G : Exterior} {U : Factor G} {B : Flash G}

theorem between (f : Survey P U) {a b : ℝ} (h : √G.p ≤ a) (d : a < b) :
    ∃ i, (f.flash i).o ∈ Ioo a b := by
  have x := (sqrt_pos.mpr G.p_pos).trans_le h
  have v := pow_le_pow_left₀ (sqrt_nonneg G.p) h 2
  rw [sq_sqrt G.p_pos.le] at v
  obtain ⟨i,k,l⟩ := f.dense _ _ v (pow_lt_pow_left₀ d x.le (show 2 ≠ 0 by decide))
  have z := (sqrt_pos.mpr G.p_pos).trans (f.flash i).outer
  rw [Flash.x] at k l
  exact ⟨i,by nlinarith only [k,x,z],by nlinarith only [l,x,d,z]⟩

theorem neighbors (f : Survey P U) {W : Set ℝ} (h : W ∈ 𝓝 B.o) :
    ∃ i k, (f.flash i).o < B.o ∧ B.o < (f.flash k).o ∧
      (f.flash i).o ∈ W ∧ (f.flash k).o ∈ W := by
  obtain ⟨a,b,⟨u,v⟩,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨i,x,y⟩ := between f (le_max_left (√G.p) a) (max_lt B.outer u)
  obtain ⟨k,r,s⟩ := between f B.outer.le v
  exact ⟨i,k,y,r,d ⟨(max_lt_iff.mp x).2,y.trans v⟩,d ⟨u.trans r,s⟩⟩

theorem choose (f : Survey P U) (n : mono U) (s : ∀ i, (f.flash i).s = B.s)
    (e : share U B.s B.o < 1) {l u : ℝ} (v : multiplier U B.o ∈ Ioo l u) :
    ∃ i k, Eligible (P i) (f.flash i) ∧ Eligible (P k) (f.flash k) ∧
      separates (point U (f.flash i)) (point U B) (point U (f.flash k)) l u := by
  have w := (nearby U B v).and ((share_cont U B).tendsto.eventually_lt_const e)
  obtain ⟨i,k,x,y,⟨a,c⟩,⟨b,d⟩⟩ := neighbors (B:=B) f w
  refine ⟨i,k,eligible (f.fits i) ?_,eligible (f.fits k) ?_,x,y,
    near_lower n (s i) x a.1,near_upper n (s k).symm y b.2⟩
  · rwa [s]
  · rwa [s]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
